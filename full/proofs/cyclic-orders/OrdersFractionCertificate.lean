import OrdersFractionJoin

/-! A common representation of a real vector on a
pair domain. The raw integers retain their separate additive
identities. Only the fractional positions carry a congruence. -/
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


structure Certificate (A t : ℕ) (D : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (g : ZMod p → ZMod p → Vec m) where
  left : ℕ
  right : ℕ
  q : ℕ
  k : ℕ
  X : ZMod p → Vec left
  V : ZMod p → Vec right
  θ : ZMod p → ZMod p → Vec q
  w : ZMod p → ZMod p → Fin q → ℤ
  z : ZMod p → ZMod p → Fin k → ℤ
  Q : Fin q → BiAffine left right
  W : Fin q → ℕ
  S : Finset (Fin k → ℤ)
  hX : Lifts (A*t^labelExp) X
  hV : Lifts (A*t^labelExp) V
  extX : Extends Z X
  extV : Extends Y V
  frX : Freiman (fun x => ∃ y, D (x,y)) X
  frV : Freiman (fun y => ∃ x, D (x,y)) V
  positions : q ≤ A*t^labelExp
  words : k ≤ A*t^wordExp
  widths : (∏ i, (1+W i)) ≤ 2^(A*t^entropyExp)
  alphabet : S.card ≤ 2^(A*t^entropyExp)
  centered : ∀ x y, D (x,y) → ∀ i, |θ x y i| ≤ 1/20000
  congr : ∀ x y, D (x,y) → ∀ i, ∃ b : ℤ, θ x y i - (Q i).eval (X x) (V y) = b
  floors : ∀ x y, D (x,y) → ∀ i, (w x y i).natAbs ≤ W i
  side : ∀ x y, D (x,y) → ∀ i, (z x y i).natAbs ≤ 2^(A*t^wordExp)
  mem : ∀ x y, D (x,y) → z x y ∈ S
  angle_law : Separate D θ
  floor_law : Separate D w
  word_law : Separate D z
  read : ∀ L : Vec m →ₗ[ℝ] ℝ, ∃ (P : BiAffine left right) (b : Vec q) (c : Vec k),
    ∀ x y, D (x,y) → L (g x y) = P.eval (X x) (V y) + dot b (θ x y) +
      dot b (cast q (w x y)) + dot c (cast k (z x y))

variable (C : Certificate A t D Z Y g)

theorem Certificate.joint :
    ∃ H : Finset ((Fin C.q → ℤ) × (Fin C.k → ℤ)),
      H.card ≤ 2^(C.q + 2*(A*t^entropyExp)) ∧
      ∀ x y, D (x,y) → (C.w x y,C.z x y) ∈ H := by
  refine ⟨box C.W ×ˢ C.S,?_,fun x y h =>
    mem_product.mpr ⟨in_box (C.floors x y h),C.mem x y h⟩⟩
  rw [card_product]
  refine (Nat.mul_le_mul (box_card C.widths) C.alphabet).trans_eq ?_
  rw [← pow_add]
  congr 1
  omega

theorem Certificate.full_width :
    (∏ i, (1+C.W i)) * (1+2^(A*t^wordExp))^C.k ≤
      2^(A*t^entropyExp+(A*t^wordExp+1)*(A*t^wordExp)) := by
  rw [pow_add (2:ℕ) (A*t^entropyExp) ((A*t^wordExp+1)*(A*t^wordExp)),
    pow_mul (2:ℕ) (A*t^wordExp+1) (A*t^wordExp)]
  refine Nat.mul_le_mul C.widths ((Nat.pow_le_pow_left ?_ _).trans
    (Nat.pow_le_pow_right (by positivity) C.words))
  rw [pow_succ (2:ℕ) (A*t^wordExp)]
  have : 1 ≤ (2:ℕ)^(A*t^wordExp) := Nat.one_le_two_pow
  omega

#print axioms Certificate.joint
#print axioms Certificate.full_width

end Cyclic.Orders.Joint.Fraction
end
