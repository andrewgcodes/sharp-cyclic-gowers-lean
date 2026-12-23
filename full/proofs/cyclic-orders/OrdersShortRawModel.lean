import OrdersShortRawInverse
import OrdersShortRawWord

/-! Transport the law through the chart. The mixed part of the
transported weighted polynomial is exactly the correction in the
ordered multiplication law, by the two identity laws. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}
variable (R : Raw d)

@[simp] lemma encode_op (x y : Vec d) :
    R.encode (R.op x y) = R.mul (R.encode x) (R.encode y) :=
  R.encode_decode _

@[simp] lemma zero_op (x : Vec d) : R.op 0 x = x := by simp [op]
@[simp] lemma op_zero (x : Vec d) : R.op x 0 = x := by simp [op]

lemma op_assoc (x y z : Vec d) : R.op (R.op x y) z = R.op x (R.op y z) :=
  R.encode_injective (by simp only [R.encode_op,R.assoc])

lemma op_law (i : Fin d) :
    Cross R.w (R.w i) (fun x y => R.op x y i - (x i + y i)) := by
  simpa only [op_zero,zero_op,Pi.zero_apply,add_zero] using (R.op_word i).mixed

def model : Model d where
  step := R.step
  w := R.w
  positive := R.positive
  degree := R.degree
  sorted := R.sorted
  mul := R.op
  assoc := R.op_assoc
  ordered x y h := by rw [op,R.encode_ordered x y h,R.decode_encode]
  law := R.op_law
  mul_integral hx hy := R.decode_integral (R.mul_integral (R.encode_integral hx) (R.encode_integral hy))

theorem model_step : R.model.step = R.step := rfl
theorem model_w : R.model.w = R.w := rfl
theorem model_level (n : ℕ) (x : Vec d) : R.model.level n x ↔ R.level n x := Iff.rfl

@[simp] theorem encode_mul (x y : Vec d) :
    R.encode (R.model.mul x y) = R.mul (R.encode x) (R.encode y) := R.encode_op x y

theorem decode_mul (x y : Vec d) :
    R.decode (R.mul x y) = R.model.mul (R.decode x) (R.decode y) := by
  apply R.encode_injective
  rw [R.encode_decode,R.encode_mul,R.encode_decode,R.encode_decode]

theorem encode_equiv_iff (x y : Vec d) :
    R.model.EquivMod x y ↔ ∃ z, integral z ∧ R.mul (R.encode x) z = R.encode y := by
  rw [Model.equiv_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,R.encode_integral ha,(R.encode_mul _ _).symm⟩
  rintro ⟨z,hz,h⟩
  refine ⟨_,R.decode_integral hz,R.encode_injective ?_⟩
  rw [R.encode_mul,R.encode_decode,h]

theorem decode_equiv_iff (x y : Vec d) :
    R.model.EquivMod (R.decode x) (R.decode y) ↔ ∃ z, integral z ∧ R.mul x z = y := by
  rw [R.encode_equiv_iff,R.encode_decode,R.encode_decode]

theorem encode_curve {g : ℤ → Vec d} (hg : R.model.Curve g) :
    R.Curve (fun x => R.encode (g x)) := R.encode_deg curveGrading (p := g) hg

theorem decode_curve {g : ℤ → Vec d} (hg : R.Curve g) :
    R.model.Curve (fun x => R.decode (g x)) := R.decode_deg curveGrading (p := g) hg

theorem encode_cube {c : Vertex a → Vec d} (hc : R.model.Cube c) :
    R.Cube (fun x => R.encode (c x)) :=
  R.encode_deg (Cyclic.Coord.BoolPoly.grading a) (p := c) hc.boolPoly

theorem decode_cube {c : Vertex a → Vec d} (hc : R.Cube c) :
    R.model.Cube (fun x => R.decode (c x)) :=
  (R.model.cube_iff _).mpr (R.decode_deg (Cyclic.Coord.BoolPoly.grading a) (p := c) hc)

theorem encode_curve_iff (g : ℤ → Vec d) :
    R.Curve (fun x => R.encode (g x)) ↔ R.model.Curve g := by
  refine ⟨fun h => ?_,R.encode_curve⟩
  simpa only [R.decode_encode] using R.decode_curve h

theorem decode_curve_iff (g : ℤ → Vec d) :
    R.model.Curve (fun x => R.decode (g x)) ↔ R.Curve g := by
  refine ⟨fun h => ?_,R.decode_curve⟩
  simpa only [R.encode_decode] using R.encode_curve h

theorem encode_cube_iff (c : Vertex a → Vec d) :
    R.Cube (fun x => R.encode (c x)) ↔ R.model.Cube c := by
  refine ⟨fun h => ?_,R.encode_cube⟩
  simpa only [R.decode_encode] using R.decode_cube h

theorem decode_cube_iff (c : Vertex a → Vec d) :
    R.model.Cube (fun x => R.decode (c x)) ↔ R.Cube c := by
  refine ⟨fun h => ?_,R.decode_cube⟩
  simpa only [R.encode_decode] using R.encode_cube h

theorem encode_commAxis (i j : Fin d) (s t : ℝ) :
    R.encode (R.model.comm (axis i s) (axis j t)) = R.commAxis i j s t := by
  rw [Model.comm,Model.inv_prod,Model.inv_axis,Model.inv_axis,
    R.encode_mul,R.encode_mul,R.encode_mul]
  simp only [encode_axis,commAxis]

#print axioms model
#print axioms encode_equiv_iff
#print axioms encode_curve_iff
#print axioms decode_cube_iff
#print axioms encode_commAxis
end Cyclic.Orders.Nil.Raw
end
