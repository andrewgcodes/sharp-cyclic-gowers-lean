import OrdersTensorCost

/-! The height bound uses the original shared
list for the fine contraction. The potentially large
coefficients of that contraction stay in the real map. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
variable {S} [NeZero p] (h : S.Bounded D n r q a)
include h


lemma Sheet.Bounded.mixed_bound (x : Point (ZMod p)) (hx : D x) :
    ‖S.mixedInput x‖ ≤ 2^(2*n) := by
  rw [two_mul,pow_add]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  obtain ⟨k,rfl⟩ := (Fintype.equivFin S.Positions).surjective j
  rcases k with ⟨i,j,l⟩ | ⟨i,j,l⟩
  · have hv : ‖(S.old i).H (companion i x)‖ ≤ 2^n := ((h.oldOK i).2.2 _ hx).1
    simp only [Sheet.mixedInput,Sheet.stack,Equiv.symm_apply_apply,Pi.smul_apply,
      norm_smul,Real.norm_eq_abs]
    rw [← Real.norm_eq_abs ((S.old i).H (companion i x) l)]
    exact mul_le_mul ((h.coarse_slot _).2 _) ((norm_le_pi_norm _ _).trans hv)
      (norm_nonneg _) (by positivity)
  · have hv : ‖(S.slope i).lower.H (companion i x)‖ ≤ 2^n := ((h.newOK i).2.2 _ hx).1
    simp only [Sheet.mixedInput,Sheet.stack,Equiv.symm_apply_apply,Pi.smul_apply,
      norm_smul,Real.norm_eq_abs]
    rw [← Real.norm_eq_abs ((S.slope i).lower.H (companion i x) l)]
    exact mul_le_mul (h.lifted.bound _ _) ((norm_le_pi_norm _ _).trans hv)
      (norm_nonneg _) (by positivity)

#print axioms Sheet.Bounded.mixed_bound

end Cyclic.Orders.Joint.Response
end
