import OrdersCrossingNext

/-! The original update is again a bounded mixture
after exchanging the two leading arguments. The cost
in bits of the public list at most doubles. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


lemma next_count {m : ℕ} (hm : Fintype.card I ≤ 2^m) :
    Fintype.card (I × I) ≤ 2^(m+m) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul hm hm

lemma update_blend (A : X p r → I → ZMod p → ZMod p → ℂ) (c : X p r → ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (q : ZMod p) (h : X p r) (t y : ZMod p) :
    twoRows (updateTest A c T N B d q) h t y =
      blend (nextList (A h) d q) (nextCoeff (A h) (c h) T N B d q) y t := by
  rw [update_rows,next_blend]

theorem update_bdd [Nonempty I] [NeZero T] [NeZero N]
    {U : X p r → I → ZMod p → ZMod p → ℂ} {b : X p r → ZMod p → I → ℂ}
    (ha : ∀ h i x, Bdd (U h i x)) (hc : ∀ h y, budget (b h y)) (d : Draw p) (q : ZMod p) :
    Bdd (updateTest U b T N B d q) := by
  intro v
  let h : X p r := Fin.tail (Fin.tail v)
  let t := v 0
  let y := Fin.tail v 0
  change ‖recenter (regressed (U h) (b h) T N B d) q t y‖ ≤ 1
  rw [next_blend]
  exact blend_bdd (next_list_bdd (ha h) d q) (next_budget (ha h) (hc h) d q) y t

#print axioms next_count
#print axioms update_blend
#print axioms update_bdd

end Cyclic.Orders.Joint.Crossing
end
