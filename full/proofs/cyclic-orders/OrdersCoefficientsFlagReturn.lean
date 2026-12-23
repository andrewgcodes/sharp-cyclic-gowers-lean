import OrdersCoefficientsFlagKernel
import OrdersGowersFlagJensen
import OrdersReturnFlagCorner

/-! The proper offsets disappear at the fourth-power test. Neither of
the parallelogram parameters is chosen before Cauchy–Schwarz. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p r n m L : ℕ} [NeZero p]

namespace Shift
variable {w : ZMod p → ℝ} {U : Fin m → ZMod p}

lemma pointwise (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (hf : ∀ z, Bdd (F z))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    (t v z : ZMod p) :
    |test (corner F) (fun h => ∑ i, b i h) t v z|^(2^r) ≤
      test (der (F univ)) (fun _ : X p r => 0) t v z := by
  have h := remove_corner hr (fun a => fourthFn (F a) v z t)
    (fun a => fourthFn_bdd (hf a) v z t) b hb t
  simp only [corner_fourth,avg,der_fourth] at h
  have ht : chi (0 : ZMod p) t = 1 := by simp [chi]
  simp only [test,trial,neg_zero,ht,mul_one]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans h

theorem comparison (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (hf : ∀ z, Bdd (F z))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    (hw : Kernel U n L w) :
    |𝔼 h, measure w (corner F h) (∑ i, b i h)|^(2^r) ≤
      𝔼 h : X p r, measure w (der (F univ) h) 0 := by
  rw [test_eq (corner F) (fun h => ∑ i, b i h),test_eq (der (F univ)) (fun _ => 0)]
  apply le_trans (Freeze.weighted _ _ (fun x => (hw.pos x).le) hw.mean (by positivity))
  refine expect_le_expect fun t _ => mul_le_mul_of_nonneg_left ?_ (hw.pos t).le
  apply le_trans (Freeze.uniform _ (by positivity))
  refine expect_le_expect fun a _ => ?_
  apply le_trans (Freeze.uniform _ (by positivity))
  exact expect_le_expect fun z _ => pointwise hr F hf b hb t a z

end Shift

theorem mixed_fourth (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (hf : ∀ z, Bdd (F z))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    {P : Finset (ZMod p)} {U : Fin m → ZMod p} {w : ZMod p → ℝ}
    (hw : Kernel U n L w) (hP : ∀ ξ ∈ P, InBox U n ξ) :
    ((𝔼 h, ∑ σ ∈ P, ‖hat (corner F h) ((∑ i, b i h)+σ)‖^4) / 2)^(2^r) ≤
      𝔼 h : X p r, ∑ ξ ∈ univ.filter (InBox U L), ‖hat (der (F univ) h) ξ‖^4 := by
  refine le_trans ?_ ((Shift.comparison hr F hf b hb hw).trans
    (expect_le_expect fun h _ => Shift.measure_upper hw (der (F univ) h)))
  refine pow_le_pow_left₀ (div_nonneg (expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by positivity) (by norm_num)) (le_trans ?_ (le_abs_self _)) _
  rw [expect_div]
  exact expect_le_expect fun _ _ => Shift.measure_lower hw hP _ _

#print axioms mixed_fourth
end Cyclic.Orders.Flag
end
