import OrdersRectMetricCommon
import OrdersRectUnary

/-! The alternating error matrix on a rectangle modifies the second
kernel identity. Its columns, across both totals, lie on one fixed
metric box after freezing. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {d r n L t k : ℕ}

abbrev Mat (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] := Q d →ₗ[ℚ] V

def Aligned (P : Tri H → Prop) (M R : H → Mat d V)
    (E J : Tri H → Mat d V) (C A B : H → Mat d (Q d)) :=
  ∀ a b c, P (a,b,c) → (C a).ker ≤ (J (a,b,c)).ker ∧
    ∀ v, v ∈ (A b).ker → v ∈ (B c).ker →
      J (a,b,c) v + E (a,b,c) v = M a v + M b v + M c v - R (a+b+c) v

def cross (E : Tri H → Mat d V) (a b c a' b' : H) :=
  E (a,b,c) - E (a,b',b+c-b') - (E (a',b,c) - E (a',b',b+c-b'))

variable {P : Tri H → Prop} {M R : H → Mat d V} {E J : Tri H → Mat d V}
  {C A B : H → Mat d (Q d)} {D₀ : Balls V} {W : Fin k → V}

lemma support (ha : Aligned P M R E J C A B) {a b c a' b' : H}
    (ht : corners P (a,b,c) (a',b')) :
    (C a).ker ≤ (J (a,b,c) - J (a,b',b+c-b')).ker ∧
    (rest C A B b c a' b').ker ≤ (J (a,b,c) - J (a,b',b+c-b') + cross E a b c a' b').ker := by
  obtain ⟨h₀,e₀⟩ := ha a b c ht.1
  obtain ⟨h₁,e₁⟩ := ha a b' (b+c-b') ht.2.1
  obtain ⟨h₂,e₂⟩ := ha a' b c ht.2.2.1
  obtain ⟨h₃,e₃⟩ := ha a' b' (b+c-b') ht.2.2.2
  constructor
  · intro v hv
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.mem_ker.mp (h₀ hv),
      LinearMap.mem_ker.mp (h₁ hv),sub_self]
  intro v hv
  simp only [rest,LinearMap.ker_prod,Submodule.mem_inf] at hv
  obtain ⟨hv,hb,hc,hb',hc'⟩ := hv
  have hs (u : H) : u+b'+(b+c-b') = u+b+c := by abel
  rw [hs] at e₁ e₃
  have u₂ := e₂ v hb hc
  have u₃ := e₃ v hb' hc'
  rw [LinearMap.mem_ker.mp (h₂ hv),zero_add] at u₂
  rw [LinearMap.mem_ker.mp (h₃ hv),zero_add] at u₃
  simp only [LinearMap.mem_ker,cross,LinearMap.add_apply,LinearMap.sub_apply]
  rw [← add_sub_assoc,← add_sub_add_comm,e₀ v hb hc,e₁ v hb' hc',u₂,u₃]
  abel

lemma compare {a b c a' b' : H} (ha : Aligned P M R E J C A B)
    (ht : corners P (a,b,c) (a',b'))
    (hE : ∀ q, P q → q.1 + q.2.1 + q.2.2 = a+b+c ∨ q.1 + q.2.1 + q.2.2 = a'+b+c →
      ∀ i, Near D₀ t L W (E q (Pi.single i 1))) :
    ∃ N : Mat d V, (C a).ker ≤ (J (a,b,c) - J (a,b',b+c-b')).ker ∧
      (rest C A B b c a' b').ker ≤ N.ker ∧ ∀ i, Near D₀ t (colCost L) W
        ((J (a,b,c) - J (a,b',b+c-b') - N) (Pi.single i 1)) := by
  obtain ⟨hm,hn⟩ := support ha ht
  refine ⟨_,hm,hn,fun i => ?_⟩
  have e₀ := hE (a,b,c) ht.1 (.inl rfl) i
  have e₁ := hE (a,b',b+c-b') ht.2.1 (.inl (by dsimp; abel)) i
  have e₂ := hE (a',b,c) ht.2.2.1 (.inr rfl) i
  have e₃ := hE (a',b',b+c-b') ht.2.2.2 (.inr (by dsimp; abel)) i
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,LinearMap.neg_apply]
  exact ((e₀.sub e₁).sub (e₂.sub e₃)).neg.mono (by unfold colCost; omega)

lemma unary_error {o : Tri H ≃ Tri H} {q : Samples H → Pair H}
    (ha : Aligned P M R E J C A B) {x : Box H} {u v : H}
    (ht : corners P (o x.1) (q x.2))
    (htot : (o x.1).1+(o x.1).2.1+(o x.1).2.2 = u)
    (htot' : (q x.2).1+(o x.1).2.1+(o x.1).2.2 = v)
    (hE : ∀ y, P y → y.1 + y.2.1 + y.2.2 = u ∨ y.1 + y.2.1 + y.2.2 = v →
      ∀ i, Near D₀ t L W (E y (Pi.single i 1)))
    {F : H → Row r H (Q d)} (hf : Test D₀ t L n (axis o q C A B) F x) :
    Target D₀ t (evalCost L) (n+n) W (fun z y =>
      J (o x.1) (F y z) - J (swapAt u (q x.2).2 (o x.1).1) (F y z)) := by
  obtain ⟨N,h₁,h₂,h₃⟩ := compare (a := (o x.1).1) (b := (o x.1).2.1) (c := (o x.1).2.2)
    (a' := (q x.2).1) (b' := (q x.2).2) ha ht (by rw [htot,htot']; exact hE)
  have h := hf W _ N h₁ h₂ h₃
  have hh : (o x.1).2.1 + (o x.1).2.2 = u - (o x.1).1 := by rw [←htot]; abel
  rw [hh] at h
  exact h

#print axioms unary_error
end Cyclic.Orders.Rect.Metric
end
