import OrdersNearFourDefs

/-! Canonical centered measurements of arbitrary cyclic frequencies. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

def center (x : ZMod p) : ℝ := (x.val:ℝ)/p - round ((x.val:ℝ)/p)

def Bohr (U : Fin d → ZMod p) (δ : ℝ) (y : ZMod p) : Prop :=
  ∀ i, |center (U i*y)| ≤ δ

lemma center_bound (x : ZMod p) : |center x| ≤ 1/2 := abs_sub_round _

lemma center_congruent (x : ZMod p) : ∃ z : ℤ, center x - (x.val:ℝ)/p = z :=
  ⟨-round ((x.val:ℝ)/p),by rw [center,Int.cast_neg]; ring⟩

@[simp] lemma center_zero (p : ℕ) : center (0 : ZMod p) = 0 := by simp [center]

lemma Bohr.mono {U : Fin d → ZMod p} {δ η : ℝ} {y : ZMod p}
    (h : Bohr U δ y) (hle : δ ≤ η) : Bohr U η y := fun i => (h i).trans hle

end Cyclic.Orders.NearFour.Exact
end
