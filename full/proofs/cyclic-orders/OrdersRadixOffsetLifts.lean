import OrdersRadixPeriodicRows

/-! Use ordinary affine expressions in signed digits to lift
physical shifts. Each component differs from the centered representative
by an integer, even if the expression crosses many periods. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}
variable {u : Sample m} {s : Point (ZMod p)} {x y : ZMod N} {K L : ℕ}
open ArrayLift (digitLine liftLine liftLine_exact sampleLine depth_line lift_exponent)
open NearFour.Exact (center)
variable [NeZero p]


def tripleEntry (p : ℕ) (a : Fin 3) : Point (ZMod p) →+ ZMod p where
  toFun x := tripleVec x a
  map_zero' := by fin_cases a <;> rfl
  map_add' := by intro x y; fin_cases a <;> rfl

def offsetLift (b : Point (ZMod p)) (w : Fin m → Point (ZMod p))
    (u : Sample m) : Vec 3 := fun a =>
  (p:ℝ)⁻¹ * liftLine (tripleEntry p a b) (fun i => tripleEntry p a (w i)) u

lemma offset_depth (b : Point (ZMod p)) (w : Fin m → Point (ZMod p)) (a : Fin 3) :
    Depth 0 1 (fun u => offsetLift b w u a) :=
  (depth_line ((tripleEntry p a b).val:ℝ)
    (fun i => ((tripleEntry p a (w i)).val:ℝ))).scale (p:ℝ)⁻¹

lemma lifted_center {q : ℤ} {b : ZMod p} (hq : (q:ZMod p) = b) :
    ∃ z : ℤ, (p:ℝ)⁻¹ * q - center b = z := by
  obtain ⟨z,hz⟩ := lift_exponent hq
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨z + round ((b.val:ℝ)/p),?_⟩
  rw [hz,center,Int.cast_add,mul_add,inv_mul_cancel_left₀ hp,← div_eq_inv_mul]
  ring

theorem offset_integral (b : Point (ZMod p)) (w : Fin m → Point (ZMod p)) (d : Fin m → ℤ) :
    Nil.integral (offsetLift b w (fun i => (d i:ℝ)) - tripleCenter (digitLine b w d)) := by
  intro a
  obtain ⟨q,hq,he⟩ := liftLine_exact (tripleEntry p a b) (fun i => tripleEntry p a (w i)) d
  have hh : (q:ZMod p) = tripleEntry p a (digitLine b w d) := by
    rw [he]
    simp only [digitLine,map_add,map_sum,map_zsmul]
  rw [Pi.sub_apply,offsetLift,hq]
  exact lifted_center hh

#print axioms tripleEntry
#print axioms offset_depth
#print axioms lifted_center
#print axioms offset_integral

end Cyclic.Orders.Joint.Radix
end
