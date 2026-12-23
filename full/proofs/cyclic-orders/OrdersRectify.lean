import OrdersRectifyTranslation

/-! Variable denominator rectification on arbitrary integer boxes.
The approximation has pointwise order at most M^102 and the
radius is independent of the side lengths. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

variable {I : Type} [Fintype I]

def inner (T : I → ℕ) (i : I) := T i / (1000*Fintype.card I)

lemma central (T : I → ℕ) :
    Region (Within T) (Within (inner T)) (base (H:=fun i => T i/4)) := by
  apply region
  · intro i
    have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have hh := Nat.mul_le_mul_right (inner T i)
      (show 2 ≤ 1000*Fintype.card I by omega)
    have h : 2*inner T i ≤ T i := hh.trans (Nat.mul_div_le _ _)
    omega
  intro i
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h : (200*Fintype.card I*inner T i)*4 ≤
      1000*Fintype.card I*inner T i := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_right_comm 200];omega)
  exact h.trans (Nat.mul_div_le _ _)

theorem variable_denominator
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T : I → ℕ) (h : Long π L)
    (hn : 0 ≤ R) (hL : (M:ℝ)^4*(4*R) ≤ L) (hR : 16*((M:ℝ)^100*R) ≤ L)
    (f : (I → ℤ) → G)
    (ha : ∀ x y, Within T x → Within T y → Within T (x+y) →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ Close π R (m • (f x+f y-f (x+y)))) :
    ∃ b : I → G, ∀ x, Within (inner T) x →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M^102 ∧
        Close π ((M:ℝ)^2 * loss I ((M:ℝ)^100*R)) (m • (f x - ∑ i, x i • b i)) :=
  slopes hdiv (central T) h hn hL hR f (fun x y h => ha x y h.1 h.2.1 h.2.2)

#print axioms variable_denominator
end Cyclic.Orders.Joint.Rectify
end
