import SharpGowersLastWave

/-! Three of the four Fourier expansions are integrated against the remaining
wave. This isolates its fourth coefficient without any fourth summation. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}


abbrev Triple (r : ℕ) := Z r × Z r × Z r

def closing (i : Triple r) := i.2.1 + i.2.2 - i.1

def jointAmp (a b c : Z r → ℂ) (i : Triple r) := a i.1 * (conj (b i.2.1) * conj (c i.2.2))

theorem joint_sum {a b c : Z r → ℂ} (ha : Summable (fun i => ‖a i‖))
    (hb : Summable (fun i => ‖b i‖)) (hc : Summable (fun i => ‖c i‖)) :
    Summable (fun i => ‖jointAmp a b c i‖) := by
  simp only [jointAmp,norm_mul,Complex.norm_conj]
  have hbc := hb.mul_of_nonneg hc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact ha.mul_of_nonneg hbc (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem mul_series {I J : Type} {a : I → ℂ} {b : J → ℂ} {A B : ℂ}
    (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun p : I × J => a p.1 * b p.2) (A * B) :=
  ha.mul hb (summable_mul_of_summable_norm (f := a) (g := b) ha.summable.norm hb.summable.norm)

theorem joint_series {a b c : Z r → ℂ} {A B C : ℂ} {w : Torus r}
    (ha : HasSum (fun i => a i * mFourier (-i) w) A)
    (hb : HasSum (fun i => conj (b i) * mFourier i w) B)
    (hc : HasSum (fun i => conj (c i) * mFourier i w) C) :
    HasSum (fun i => jointAmp a b c i * mFourier (closing i) w) (A * (B * C)) := by
  refine (mul_series ha (mul_series hb hc)).congr_fun fun i => ?_
  rw [jointAmp,closing,sub_eq_add_neg,mFourier_add,mFourier_add]
  ring

variable [AddCommGroup E]
open Gowers (delta)

def vertex (F G : E → Torus r → ℂ) (q : E × E) (x : E) (i : Triple r) :=
  jointAmp (cross F G x) (cross F G (x+q.1)) (cross F G (x+q.2)) i *
    cross F G (x+q.1+q.2) (closing i)

namespace Field
variable (hF : Field m F) (hG : Field m G)
include hF hG

theorem vertex_sum (q : E × E) (x : E) :
    HasSum (vertex F G q x)
      (∫ w, delta q.1 (delta q.2 (wave F G w)) x ∂haar r) := by
  let z := x+q.1+q.2
  have hm : Measurable (fun w => wave F G w z) := (hF.wave_meas hG).of_uncurry_right
  have he := integrate_test (k := closing) (joint_sum
    (hF.cross_bound hG x).1 (hF.cross_bound hG (x+q.1)).1 (hF.cross_bound hG (x+q.2)).1)
    (fun w => joint_series (hF.wave_series hG x w) (hF.conj_wave_series hG (x+q.1) w)
      (hF.conj_wave_series hG (x+q.2) w))
    hm (fun w => hF.wave_unit hG w z)
  simp only [hF.wave_coeff hG] at he
  have heq (w : Torus r) : delta q.1 (delta q.2 (wave F G w)) x =
      wave F G w x * (conj (wave F G w (x+q.1)) * conj (wave F G w (x+q.2))) *
      wave F G w z := by
    simp only [delta,map_mul,Complex.conj_conj,z]
    ring
  simp only [heq]
  exact he

end Field
#print axioms Field.vertex_sum
end Cyclic.Sharp.Last
