import OrdersFractionCertificate

/-! Permit later restrictions in the other two
directions without changing any functions, coefficients,
widths or selected integer alphabets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale] {E : ZMod p × ZMod p → Prop} {g : ZMod p → ZMod p → Vec m}


def Certificate.mono (C : Certificate A t D Z Y g)
    (he : ∀ u, E u → D u) (hab : A ≤ B) : Certificate B t E Z Y g := by
  have h₁ := Nat.mul_le_mul_right (t^labelExp) hab
  have h₂ := Nat.mul_le_mul_right (t^wordExp) hab
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (t^entropyExp) hab)
  refine ⟨C.left,C.right,C.q,C.k,C.X,C.V,C.θ,C.w,C.z,C.Q,C.W,C.S,
    C.hX.mono h₁,C.hV.mono h₁,C.extX,C.extV,?_,?_,C.positions.trans h₁,C.words.trans h₂,
    C.widths.trans h₃,C.alphabet.trans h₃,
    fun x y h => C.centered x y (he _ h),fun x y h => C.congr x y (he _ h),
    fun x y h => C.floors x y (he _ h),
    fun x y h i => (C.side x y (he _ h) i).trans (Nat.pow_le_pow_right (by decide) h₂),
    fun x y h => C.mem x y (he _ h),restrict_pair C.angle_law he,
    restrict_pair C.floor_law he,restrict_pair C.word_law he,?_⟩
  · have hu (x) (hx : ∃ y, E (x,y)) : ∃ y, D (x,y) := ⟨_,he _ hx.choose_spec⟩
    exact fun _ _ _ _ u v w z => C.frX _ _ _ _ (hu _ u) (hu _ v) (hu _ w) (hu _ z)
  · have hu (y) (hy : ∃ x, E (x,y)) : ∃ x, D (x,y) := ⟨_,he _ hy.choose_spec⟩
    exact fun _ _ _ _ u v w z => C.frV _ _ _ _ (hu _ u) (hu _ v) (hu _ w) (hu _ z)
  intro L
  obtain ⟨P,b,c,h⟩ := C.read L
  exact ⟨P,b,c,fun x y hx => h x y (he _ hx)⟩

theorem hereditary (he : ∀ u, E u → D u) (hab : A ≤ B)
    (h : Nonempty (Certificate A t D Z Y g)) : Nonempty (Certificate B t E Z Y g) :=
  h.map (fun C => C.mono he hab)

#print axioms hereditary

end Cyclic.Orders.Joint.Fraction
end
