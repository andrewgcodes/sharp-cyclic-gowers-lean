import OrdersGowersPureAction
import OrdersGowersPureJensen

/-! Changing a displacement lift multiplies a derivative by a character
and a unit constant. Both leave the Fourier fourth moment unchanged. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}

open Twist (castZ dot action derivative row phase_add phase_norm)

lemma modulated_coeff {g h : Torus s → ℂ} {z : ℂ} {k : Z s}
    (he : ∀ t, g t = z * mFourier k t * h t) (l : Z s) :
    mFourierCoeff g l = z * mFourierCoeff h (l-k) := by
  rw [coeff_integral,coeff_integral,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [he,show -(l-k) = -l+k by abel,mFourier_add]
  ring

lemma modulated_fourth {g h : Torus s → ℂ} {z : ℂ} {k : Z s}
    (hz : ‖z‖ = 1) (he : ∀ t, g t = z * mFourier k t * h t) :
    fourth g = fourth h := by
  unfold fourth
  simp only [modulated_coeff he,norm_mul,hz,one_mul]
  exact (Equiv.subRight k).tsum_eq (fun l => ‖mFourierCoeff h l‖^4)

lemma phase_fourth {g h : Torus s → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (he : ∀ t, g t = z * h t) : fourth g = fourth h := by
  apply modulated_fourth (k := 0) hz
  intro t
  rw [mFourier_zero,ContinuousMap.one_apply,mul_one,he]

variable (h : Twist.Conditions M B θ f)
include h

lemma displacement (z : Vec d) :
    ∃ (c : ℂ) (l : Z d), ‖c‖ = 1 ∧ ∀ y,
      derivative B f z y = c * Gowers.e (dot l y) * row B f (Ext.torus z) (Ext.torus y) := by
  let a := Ext.rep (Ext.torus z)
  let n := Ext.floorTuple z
  have ha : a + castZ n = z := Split.split_rep z
  let l := M *ᵥ n
  let c := θ n * Gowers.e (B a (castZ n))
  refine ⟨c,l,by rw [norm_mul,h.norm_phase,phase_norm,mul_one],fun y => ?_⟩
  have he : action B z l f y = c * action B a 0 f y := by
    simpa only [zero_add,ha] using h.reindex a 0 n y
  have hh : Gowers.e (dot l y) * action B z l f y =
      Gowers.e (-B z y) * f (y+z) := by
    rw [action,← mul_assoc,← phase_add,show dot l y + -(B z y + dot l y) = -B z y by ring]
  rw [h.row_eval,derivative,← hh,he,derivative,action,Twist.dot_zero,add_zero]
  change Gowers.e (dot l y) * (c * (Gowers.e (-B a y) * f (y+a))) * conj (f y) =
    c * Gowers.e (dot l y) * (Gowers.e (-B a y) * f (y+a) * conj (f y))
  ring

lemma lift_fourth (i : Primitive d s) (x z : Vec d) :
    fourth (fun t => derivative B f z (x+i.re (Ext.rep t))) =
      fourth (slice i.torus (row B f (Ext.torus z)) (Ext.torus x)) := by
  obtain ⟨c,l,hc,he⟩ := displacement h z
  apply modulated_fourth (z := c * Gowers.e (dot l x)) (k := i.dual l)
    (by rw [norm_mul,phase_norm,hc,mul_one])
  intro t
  have ht : mFourier (i.dual l) t = Gowers.e (dot l (i.re (Ext.rep t))) := by
    rw [i.dual_char]
    exact Twist.mFourier_dot l _
  rw [he,Twist.dot_add,phase_add,ht,Ext.torus_add,slice,← mul_assoc c]
  rfl

#print axioms modulated_fourth
#print axioms displacement
#print axioms lift_fourth

end Cyclic.Orders.Nil.Pure
end
