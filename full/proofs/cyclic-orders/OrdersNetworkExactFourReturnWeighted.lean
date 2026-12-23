import OrdersNetworkExactFourReturnSquare

/-! Use two independent shifts from the same kernel. Their difference
already supplies the positive autocorrelation weight, so the original
frequency box suffices for the final spectral estimate. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing

def law (hw : Kernel γ n L w) : Law (ZMod p) where
  mass y := w y / Fintype.card (ZMod p)
  nn y := div_nonneg (hw.pos y).le (by positivity)
  total := by rw [← sum_div,← Fintype.expect_eq_sum_div_card]; exact hw.mean

lemma law_avg (hw : Kernel γ n L w) (f : ZMod p → ℝ) :
    (law hw).avg f = 𝔼 x, w x * f x := by
  simp only [law,Law.avg,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,sum_div]

lemma commute {α β : Type} [Fintype α] [Fintype β] (μ : Law β) (f : α → β → ℝ) :
    (𝔼 x, μ.avg (f x)) = μ.avg (fun i => 𝔼 x, f x i) := by
  simp only [Law.avg,expect_sum_comm,← mul_expect]

lemma smooth_sq (hw : Kernel γ n L w) (f : ZMod p → ℂ) (x : ZMod p) :
    ‖smooth w f x‖^2 = (law hw).avg (fun y => (law hw).avg
      (fun z => (f (x+y) * conj (f (x+z))).re)) := by
  have h (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [h,smooth,conj_expect,expect_mul]
  simp only [law_avg,mul_expect,Complex.re_expect,map_mul,Complex.conj_ofReal]
  refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
  rw [mul_assoc, mul_left_comm (f (x+y)) (w z:ℂ),Complex.re_ofReal_mul,Complex.re_ofReal_mul]

lemma identity (hw : Kernel γ n L w) (F : Fin 4 → ZMod p → ℂ) :
    score w F =
      ((law hw).prod (law hw)).avg (fun a => (square (two F a.1 a.2)).re) := by
  let μ := (law hw).prod (law hw)
  have h (h : Pair p) (x : ZMod p) :
      ‖smooth w (Cubic.mixed F h) x‖^2 =
        μ.avg (fun a => (Cubic.mixed (two F a.1 a.2) h x).re) := by
    simp only [μ,Law.avg_prod,two_mixed,smooth_sq hw]
  simp only [score,h]
  have hi (v : Pair p) := commute μ (fun (x : ZMod p) a => (Cubic.mixed (two F a.1 a.2) v x).re)
  simp_rw [hi]
  rw [commute μ (fun v a => 𝔼 x, (Cubic.mixed (two F a.1 a.2) v x).re)]
  simp only [square,Complex.re_expect,μ]

lemma fourth_mean {α : Type} [Fintype α] (μ : Law α) (f : α → ℝ) :
    μ.avg f ^ 4 ≤ μ.avg (fun x => f x ^ 4) := by
  have h := (pow_le_pow_left₀ (sq_nonneg _) (μ.avg_sq f) 2).trans (μ.avg_sq (fun x => f x^2))
  simpa only [← pow_mul] using h

theorem collapse (hw : Kernel γ n L w) {F : Fin 4 → ZMod p → ℂ}
    (hF : ∀ i, Bdd (F i)) : score w F ^ 4 ≤ score w (fun _ => F 0) := by
  rw [identity hw,identity hw]
  exact (fourth_mean _ _).trans (Law.avg_mono _ (fun a _ => fourth hF a.1 a.2))

#print axioms collapse
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
