import OrdersCoefficientsCommon
import OrdersDropMetric
import OrdersRectMetric
import OrdersReturnMetricShift
import OrdersDropMetricLast
import OrdersRectMetricBase

/-! The nested induction for ordered tables. All four losses in density
are linear in the dyadic exponent. The four bit budgets compose by powers. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r n L c : ℕ}

lemma rates (hn : 2 ≤ n) (hl : n ≤ L) (hc : 1 ≤ c) :
    2 ≤ c*n ∧ c*n ≤ L^c ∧ L ≤ L^c ∧ n ≤ c*n := by
  have h := Nat.le_mul_of_pos_left n hc
  exact ⟨hn.trans h,(Nat.mul_le_mul_left _ hl).trans
    ((Nat.mul_comm c L).le.trans (Nat.mul_le_pow (by omega) _)),
    Nat.le_self_pow (by omega) _,h⟩

theorem table_step (h₁ : TableReturn m r) (h₂ : TableReturn m (r+1)) :
    TableReturn (m+1) r := by
  obtain ⟨a,ha,hcommon⟩ := common m r h₁
  obtain ⟨b,hb,hdrop⟩ := Drop.Metric.reduce m r
  obtain ⟨c,hc,hrect⟩ := Rect.Metric.reduce m r
  obtain ⟨e,he,hshift⟩ := Return.Metric.shift m r h₂
  let C := e*(c*(b*a)) + (a*b*c*e+a*b*c+a*b+a)
  refine ⟨C,by
    have hp : 0 < e*(c*(b*a)) := by positivity
    exact hp.trans_le (Nat.le_add_right _ _),?_⟩
  intro n L t d hn hl hd H V _ _ _ _ B hB A F P hA hf hp hF
  obtain ⟨hn₁,hl₁,hu₁,hv₁⟩ := rates hn hl ha
  obtain ⟨hn₂,hl₂,hu₂,hv₂⟩ := rates hn₁ hl₁ hb
  obtain ⟨hn₃,hl₃,hu₃,hv₃⟩ := rates hn₂ hl₂ hc
  obtain ⟨_,_,W,T,S,M,h₅⟩ := hcommon hn hl hd B hB A F P hA hf hp hF
  have h₆ := hdrop hn₁ hl₁ B hB h₅
  obtain ⟨_,W',T',S',M',h₉⟩ := hrect hn₂ hl₂ B hB h₆
  have hu := hu₁.trans (hu₂.trans hu₃)
  have hv := hv₁.trans (hv₂.trans hv₃)
  have ht : t ≤ ((L^a)^b)^c * ((L^a)^b * (L^a * t)) := by
    apply le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < L^a))
    apply le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < (L^a)^b))
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨j,Y,hj,hY,hout⟩ := hshift hn₃ hl₃ (hd.trans hu) B hB A F P
    (hA.trans (Nat.pow_le_pow_right (by decide) hu)) hf hp
    (hF.mono hv hu (fun _ h => h.mono ht (fun _ h => h.mono hu))) h₉
  have hh : (((L^a)^b)^c)^e ≤ L^C := by
    simp only [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold C; omega)
  have hcost : (((L^a)^b)^c)^e * (((L^a)^b)^c * ((L^a)^b * (L^a * t))) ≤ L^C*t := by
    simp only [← mul_assoc,← pow_mul]
    apply Nat.mul_le_mul_right
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have hrate : e*(c*(b*(a*n))) ≤ C*n := by
    rw [← mul_assoc b,← mul_assoc c,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  exact ⟨j,Y,hj.trans hh,fun i => (hY i).mono hh,
    hout.mono hrate (fun _ h => h.mono hcost (fun _ h => h.mono hh))⟩

theorem chain_zero : ChainReturn 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n L d t hn hl hd H V _ _ _ _ B _ F P _ _
  refine ⟨1,fun _ => F Fin.elim0,0,by rw [pow_one]; omega,
    fun _ => Or.inl ⟨_,trivial,rfl⟩,D.zero,?_⟩
  intro z
  rw [Subsingleton.elim z Fin.elim0,Pi.zero_apply,sub_zero]
  exact ⟨_,(IBox.one _ _).rational,by rw [sub_self]; exact B.zero _⟩

theorem induction (s : ℕ) :
    ChainReturn s ∧ ∀ m r, m+r = s → TableReturn m r := by
  induction s with
  | zero =>
    refine ⟨chain_zero,?_⟩
    intro m r h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    exact Rect.Metric.base 0 chain_zero
  | succ s ih =>
    have h := Drop.Metric.last s (ih.2 s 0 rfl)
    refine ⟨h,?_⟩
    intro m
    induction m with
    | zero =>
      intro r hr
      rw [zero_add] at hr
      subst r
      exact Rect.Metric.base _ h
    | succ m hm =>
      intro r hr
      exact table_step (ih.2 m r (by omega)) (hm (r+1) (by omega))

theorem chain_return (k : ℕ) : ChainReturn k := (induction k).1
theorem split_return (m r : ℕ) : TableReturn m r := (induction (m+r)).2 _ _ rfl

#print axioms table_step
#print axioms chain_return
#print axioms split_return
end Cyclic.Orders.Coefficients
end
