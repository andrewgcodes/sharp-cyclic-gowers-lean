import OrdersPinMean

/-! The ambient groups for different transitions can differ.
The common coordinates need to identify each of the two sections. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {I X Y G : Type} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G]

def links (y : Y → G) (x : X → G) :=
  (univ.image y) - (univ.image x)

def Agrees (y : Y → G) (x : X → G) (F : I → Y → ℂ) (H : I → X → ℂ)
    (active : I → Prop) (ε : ℝ) :=
  ∀ i j, active i → active j → ∀ b a b' a', y b - x a = y b' - x a' →
    ‖ratio (F i) (F j) b * conj (ratio (H i) (H j) a) -
     ratio (F i) (F j) b' * conj (ratio (H i) (H j) a')‖ ≤ ε

def rowEnergy (u : I → ℝ) (H : I → X → ℂ) :=
  pair u fun i j => ‖∑ a, ratio (H i) (H j) a‖

lemma rowEnergy_nonneg {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (H : I → X → ℂ) :
    0 ≤ rowEnergy u H := sum_nonneg fun i _ => sum_nonneg fun j _ =>
  mul_nonneg (mul_nonneg (hu i) (hu j)) (norm_nonneg _)

lemma mix_energy {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (H : I → X → ℂ)
    (w : I → ℂ) (hw : ∀ i, 0 < u i → ‖w i‖ = 1) :
    (∑ a, ‖mix u (fun i => w i * H i a)‖^2) ≤ rowEnergy u H := by
  simp_rw [mix_sq]
  rw [pair_sum]
  refine pair_mono hu fun i j hi hj => ?_
  rw [← Complex.re_sum]
  apply (Complex.re_le_norm _).trans
  have he (a) : w i * H i a * conj (w j * H j a) =
      w i * conj (w j) * ratio (H i) (H j) a := by rw [ratio,map_mul];ring
  simp_rw [he]
  rw [← mul_sum,norm_mul,norm_mul,Complex.norm_conj,hw i hi,hw j hj,one_mul,one_mul]

omit [Fintype I] [Fintype X] in
lemma ratio_norm {H : I → X → ℂ} {i j : I} (a : X) (hi : ‖H i a‖ = 1) (hj : ‖H j a‖ = 1) :
    ‖ratio (H i) (H j) a‖ = 1 := by rw [ratio,norm_mul,Complex.norm_conj,hi,hj,one_mul]

omit [Fintype X] [Fintype Y] in
lemma align {y : Y → G} {x : X → G} {F : I → Y → ℂ} {H : I → X → ℂ}
    {active : I → Prop} {u : I → ℝ} {ε : ℝ} (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ i, 0 < u i → active i) (h : Agrees y x F H active ε)
    (hH : ∀ i, active i → ∀ a, ‖H i a‖ = 1) (w : I → ℂ) (hw : ∀ i, ‖w i‖ = 1)
    (b₀ : Y) (a₀ : X) (b : Y) (a : X) (he : y b - x a = y b₀ - x a₀) :
    ‖mix u (fun i => w i * F i b)‖^2 ≤
      ‖mix u (fun i => w i * F i b₀ * conj (H i a₀) * H i a)‖^2 + (∑ i, u i)^2 * ε := by
  rw [mix_sq,mix_sq,← pair_const,← pair_add]
  refine pair_mono hu fun i j hi hj => ?_
  let z := w i * conj (w j) * ratio (H i) (H j) a
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_mul,norm_mul,Complex.norm_conj,hw,hw,
      ratio_norm a (hH i (ha i hi) a) (hH j (ha j hj) a),one_mul,one_mul]
  have h₁ := h i j (ha i hi) (ha j hj) b a b₀ a₀ he
  have hz' : (z * (ratio (F i) (F j) b * conj (ratio (H i) (H j) a) -
     ratio (F i) (F j) b₀ * conj (ratio (H i) (H j) a₀))).re ≤ ε := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,hz,one_mul]
    exact h₁
  have ht : ratio (H i) (H j) a * conj (ratio (H i) (H j) a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ratio_norm a (hH i (ha i hi) a) (hH j (ha j hj) a)]
    simp
  rw [← sub_le_iff_le_add',← Complex.sub_re]
  refine le_trans (le_of_eq (congrArg Complex.re ?_)) hz'
  rw [mul_sub]
  apply congrArg₂ (· - ·)
  · calc
      _ = w i * F i b * conj (w j * F j b) *
          (ratio (H i) (H j) a * conj (ratio (H i) (H j) a)) := by rw [ht,mul_one]
      _ = _ := by unfold z ratio; simp only [map_mul]; ring
  · unfold z ratio
    simp only [map_mul,Complex.conj_conj]
    ring

end Cyclic.Orders.Joint.Pin
end
