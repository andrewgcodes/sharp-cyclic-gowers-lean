import OrdersPolarOpened

/-! Convert the exact real sheet to its actual
frequency units. Divide by the original scalar multiplier
before any coefficient is rounded. -/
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
open Reclose (Retraction enlarged insertTop)
open NearFour.Exact (Tracks)
open NearFour.Exact.Periods (dot)
open Polarize (letters opened external opening)
variable {S} {A B t m : ℕ} {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {ω : Fin m → Vec (S.q+S.width)}
    {ξ : Point (ZMod p) → ZMod p}


variable (S) in
def Sheet.ratio : ℝ := (p:ℝ)/S.D

variable (S) in
def Sheet.outside (x : Point (ZMod p)) := external p (S.ratio • S.V) (S.word x)

lemma Sheet.table_scaled (x : Point (ZMod p)) :
    ev (S.ratio • S.V) (S.word x) = S.ratio * S.table x := by
  unfold table ev
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,zsmul_eq_mul,smul_eq_mul]
  ring

lemma Sheet.frequency_units [NeZero p] (hD : 1 ≤ S.D)
    {x : Point (ZMod p)} {e : Vec (S.q+S.width+m)} {b : Vec (S.q+S.width+m)}
    (hb : ∀ v, dot b v = S.ratio * enlarged S.fullMap ω v)
    (h : enlarged S.fullMap ω e + S.table x =
      S.target (fun z => ((ξ z).val:ℝ)/p) x) :
    ((ξ x).val:ℝ) = S.ratio * (S.pure x).1 + dot b e + ev (S.ratio • S.V) (S.word x) := by
  rw [hb,Sheet.table_scaled,add_assoc,← mul_add,← mul_add,h,Sheet.target,nsmul_eq_mul,
    show ∀ a b : ℝ, a + (b-a) = b by intros; abel,Sheet.ratio]
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hd : (S.D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  field_simp

#print axioms Sheet.table_scaled
#print axioms Sheet.frequency_units

end Cyclic.Orders.Joint.Response
end
