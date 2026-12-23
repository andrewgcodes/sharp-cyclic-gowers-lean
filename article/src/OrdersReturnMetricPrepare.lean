import OrdersCoefficientsPrepare
import OrdersOrderedMetricBasic
import OrdersNetworkUses

/-! Prepare the original slices and representatives of the actual
defects. A prototype can carry arbitrary values, so only the assignment
of an input pair to its prototype is used in choosing the representatives. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Coefficients Ordered Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r d n L t c C : ℕ} {B : Balls V} {P : Fin d → V} {A : Finset V}

def supply (c L : ℕ) : ℕ := (4*L)^c
def supplyCost (c L : ℕ) : ℕ := (supply c L * (3 + supply c L + 1) + supply c L)
  + supply c L*3 + 4*L

lemma supply_growth (c : ℕ) : Growth (supplyCost c) := by
  have h := (Growth.const 4).mul Growth.base
  have k := h.pow c
  have a := Growth.const 3
  exact (((k.mul ((a.add k).add (Growth.const 1))).add k).add (k.mul a)).add h

omit [Module ℚ V] in
lemma occurs {v : V} (h : v ∈ A) : v ∈ alphabet A 1 := by
  simpa only [sub_self,zero_add] using
    (alphabet_step (A := A) (k := 0) (x := v) (y := v) (z := v) h h h)

omit [Module ℚ V] in
lemma provenance : ∀ v ∈ alphabet A 1, Uses 3 A v := by
  intro v hv
  obtain ⟨W,hW,h⟩ := alphabet_signed hv
  exact ⟨_,le_rfl,W,hW,h.rational.mono (Nat.zero_le _)⟩

lemma prepare_one (h : LiftAt m r c) (hn : 2 ≤ n) (hl : n ≤ L) (hd : d ≤ L)
    (hC : c*3 ≤ C) (hcost : supplyCost c L ≤ L^C)
    (hb : Short.Lift.Stable B) (hA : A.card ≤ 2^L) (hp : ∀ i, P i ∈ A)
    (F : Tab m r H V) (hf : ∀ p x z, F p x z ∈ alphabet A 1)
    (hF : Table m r (3*n) (4*L) (Thick B (3*t) (RBox (4*L) P)) F) :
    Model m r (C*n) (L^C) B (L^C*t) A P F := by
  have he : (alphabet A 1).card ≤ 2^(4*L) := by
    apply (alphabet_card A _).trans ((Nat.pow_le_pow_left hA _).trans ?_)
    rw [← pow_mul,pow_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨a,T,M,ha,hT,hm,hf'⟩ := h (by omega : 2 ≤ 3*n)
    (by omega : 3*n ≤ 4*L) (by omega : d ≤ 4*L)
    B hb (alphabet A 1) F P he hf (fun i => occurs (hp i)) hF
  have h₁ : c*(3*n) ≤ C*n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hC
  have h₂ : (4*L)^c ≤ L^C := by unfold supplyCost supply at hcost; omega
  have h₃ : (4*L)^c*(3*t) ≤ L^C*t := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold supplyCost supply at hcost; omega)
  exact ⟨a,T,M,ha.trans h₂,⟨hT.1.mono h₁,fun p => (hT.2.1 p).mono h₁ h₂,
    fun p x z => (hT.2.2 p x z).bits_mono h₂⟩,fun i => ((hm i).bind provenance).mono
      (by unfold supplyCost supply at hcost; omega),hf'.mono h₁
      (fun _ hx => hx.mono h₃ (fun _ hy => hy.mono h₂))⟩

omit [Fintype H] in
lemma prepare_defects (hL : 2 ≤ L) {F : H → Tab m r H V}
    (hf : ∀ a p x z, F a p x z ∈ A)
    (h : ∀ a, Table m r n L (Thick B t (RBox L P)) (F a)) (a b : H) :
    (∀ p x z, (F a + F b - F (a+b)) p x z ∈ alphabet A 1) ∧
    Table m r (3*n) (4*L) (Thick B (3*t) (RBox (4*L) P)) (F a + F b - F (a+b)) := by
  constructor
  · intro p x z
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_right_comm]
    exact alphabet_step (hf a p x z) (hf (a+b) p x z) (hf b p x z)
  · have ha : Table m r (n+n) (L+L) (Thick B (t+t) (RBox (L+L+1) P)) (F a + F b) :=
      (h a).add (h b) (fun _ _ => thick_add)
    have hb : Table m r (n+n+n) (L+L+L)
        (Thick B (t+t+t) (RBox (L+L+1+L+1) P)) (F a + F b - F (a+b)) :=
      ha.sub (h _) (fun _ _ => thick_diff)
    exact hb.mono (by omega) (by omega)
      (fun _ h' => h'.mono (by omega) (fun _ hy => hy.mono (by omega)))

theorem prepare (m r : ℕ) (h : ∃ c : ℕ, 1 ≤ c ∧ LiftAt m r c) :
    ∃ C : ℕ, 1 ≤ C ∧ PrepareAt m r C := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨b,hb⟩ := supply_growth c
  let C := c*3+b
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L t d hn hl hd H V _ _ _ _ B hB A F P hA hmem hp hF
  have hcost : supplyCost c L ≤ L^C := (hb L (hn.trans hl)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  have hC : c*3 ≤ C := Nat.le_add_right _ _
  have hL' : 4*L ≤ L^C := (show 4*L ≤ supplyCost c L from Nat.le_add_left _ _).trans hcost
  have hn' : 2*n ≤ C*n := Nat.mul_le_mul_right _ (by omega)
  have ht' : t+t ≤ L^C*t := by
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmodel := prepare_one (H := H) (t := t) h hn hl hd hC hcost hB hA hp
  obtain ⟨hs,G,_,hg⟩ := table_succ.mp hF
  let f := slice F
  have hf (a p x z) : f a p x z ∈ A := hmem _ _ _
  constructor
  · intro a
    exact hmodel _ (fun p x z => occurs (hf a p x z))
      ((hs a).mono (by omega) (by omega)
        (fun _ h' => h'.mono (by omega) (fun _ hy => hy.mono (by omega))))
  choose i hi using hg
  let index := fun z : H × H => i z.1 z.2
  let rep := Function.invFun index
  obtain ⟨u,hu⟩ := decode (X := Ordered.Idx n)
    (show Counting.size (Ordered.Idx n) ≤ 2^(C*n) by
      rw [idx_size']; exact pow_le_pow_right₀ (by norm_num) (by omega))
  let actual := fun z : H × H => f z.1 + f z.2 - f (z.1+z.2)
  refine ⟨fun j => actual (rep (u j)),?_,?_⟩
  · intro j
    obtain ⟨ha,hg⟩ := prepare_defects (hn.trans hl) hf hs (rep (u j)).1 (rep (u j)).2
    exact hmodel _ ha hg
  · intro a b
    obtain ⟨j,hj⟩ := hu (i a b)
    refine ⟨j,?_⟩
    let z := rep (u j)
    have hz : i z.1 z.2 = i a b := by
      change index (rep (u j)) = i a b
      rw [hj]
      exact Function.invFun_eq (show ∃ z, index z = i a b from ⟨(a,b),rfl⟩)
    have he := hi z.1 z.2
    rw [hz] at he
    have hh : Err m r (n+n) (Thick B (t+t) (RBox (L+L+1) P))
        ((actual (a,b)-G (i a b)) - (actual z-G (i a b))) :=
      (hi a b).sub he (fun _ _ => thick_diff)
    rw [sub_sub_sub_cancel_right] at hh
    exact hh.mono (by omega) (fun _ h' => h'.mono ht' (fun _ hy => hy.mono (by omega)))

#print axioms prepare
end Cyclic.Orders.Return.Metric
end
