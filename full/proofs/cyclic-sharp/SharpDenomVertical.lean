import SharpDenomVerticalKernel
import SharpDenomVerticalCoefficients
import SharpDenomNilProjected

/-! Weight coordinates for the vertical Fourier argument. In particular,
the abstract rank selection theorem applies with the kernel of the
actual integer matrix constructed from the top character. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Module
variable (χ : Z (count G 3))

theorem vertical_basis {a b k n : ℕ}
    (hM : (M G χ).rank ≤ a*n)
    {S : Set (VecQ (count G 2))} {w : VecQ (count G 2)} (hw : w ∈ S)
    (U : Submodule ℚ (VecQ (count G 2) ⧸ (Mrat G χ).range))
    (o : VecQ (count G 2) ⧸ (Mrat G χ).range)
    (hu : finrank ℚ U ≤ b*n) (hs : ∀ x ∈ S, (Mrat G χ).range.mkQ x - o ∈ U)
    (η : VecQ (count G 2))
    (hS : ∀ x ∈ S, Nil.rankOn (Mrat G χ).ker (form G (x-η)) ≤ k*n) :
    Nil.codim (Mrat G χ).ker ≤ a*n ∧
    finrank ℚ (Nil.weight (Mrat G χ).range S w) ≤ (a+b)*n ∧
    ∃ β : Nil.FinBasis (Nil.weight (Mrat G χ).range S w),
      (∀ i, (∃ j, (β i).val = Mrat G χ (Pi.single j 1)) ∨ ∃ x ∈ S, (β i).val = x-w) ∧
      (∀ i, Nil.rankOn (Mrat G χ).ker (form G (β i).val) ≤ 2*k*n) ∧
      ∑ i, Nil.rankOn (Mrat G χ).ker (form G (β i).val) ≤ (a+b)*(2*k)*n^2 := by
  have h := Nil.projected_selection (Mrat G χ) (Pi.basisFun ℚ (Fin (count G 1)))
    ((Mrat_rank G χ).le.trans hM) hw U o hu hs (form G) (fun _ => image_vanish G χ _) η hS
  simpa only [Pi.basisFun_apply] using h

#print axioms point_eq
#print axioms mul_point
#print axioms conjugation
#print axioms section_shift
#print axioms project_translate
#print axioms w₂_integer
#print axioms w₃_integer
#print axioms kernel_lie
#print axioms kernel_torus_eq
#print axioms kernel_torus_connected
#print axioms vertical_basis

end Cyclic.Sharp.Vertical
end
