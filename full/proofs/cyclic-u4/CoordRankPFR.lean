import CoordRank
import PFR.WeakPFR

/-! Discharge the integer PFR input using the pfr library. -/
noncomputable section
namespace Cyclic.Coord.Rank
open Cube Module
open scoped Pointwise
set_option autoImplicit false

theorem weakPFR : WeakPFR := by
  intro d A hfin hA K hK
  exact weak_PFR_int (G := Fin d → ℤ) hA hK

theorem thin_unconditional (a : ℕ) {H : Type} [AddCommGroup H] [DecidableEq H]
    {L d : ℕ} {K : ℝ} (A : Finset (H × (Fin d → ℤ))) (hA : A.Nonempty)
    (hL : 1 ≤ L) (hK : 2 ≤ K) (hbits : K ≤ 2^L) (hd : len (A-A) ≤ K^a * len A) :
    ∃ S ⊆ A, len A / K^(120*a+1) ≤ len S ∧
      finrank ℚ (Submodule.span ℚ (Set.range (fun x : ↥S => Short.rat x.val.2))) ≤
        (120*a+1)*L :=
  thin weakPFR a A hA hL hK hbits hd

#print axioms weakPFR
#print axioms thin_unconditional
end Cyclic.Coord.Rank
