import OrdersDropFlagClusters

/-! The supported test is paired with the smoothed function by Parseval.
Only the modulus of the multiplier is relevant. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false
namespace Cluster
variable {p : ℕ} [NeZero p]

def fourier (H : ZMod p → ZMod p → ℝ) (ξ u : ZMod p) :=
  hat (fun y => (H y ξ:ℂ)) u

def smooth (w : ZMod p → ℝ) (H : ZMod p → ZMod p → ℝ) (y ξ : ZMod p) :=
  𝔼 z, w z * H (y+z) ξ

def band (P : Finset (ZMod p)) := P ×ˢ (univ : Finset (ZMod p))

lemma pairing_eq (P : Finset (ZMod p)) (H D : ZMod p → ZMod p → ℝ) :
    (pairing P H D:ℂ) = ∑ z ∈ band P, fourier H z.1 z.2 * conj (fourier D z.1 z.2) := by
  unfold pairing band
  rw [expect_sum_comm,Complex.ofReal_sum,sum_product]
  apply sum_congr rfl
  intro ξ _
  have hd (y) : (D y ξ:ℂ) = ∑ u, conj (fourier D ξ u) * conj (chi u y) := by
    simpa only [map_sum,map_mul,Complex.conj_ofReal,fourier] using
      (congrArg (starRingEnd ℂ) (inversion (fun y => (D y ξ:ℂ)) y)).symm
  rw [Complex.ofReal_expect]
  simp_rw [Complex.ofReal_mul,hd,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => lhs; rw [fourier,hat]
  rw [expect_mul]
  apply expect_congr rfl
  intro y _
  ring

lemma norm_eq (P : Finset (ZMod p)) (H : ZMod p → ZMod p → ℝ) :
    ∑ z ∈ band P, ‖fourier H z.1 z.2‖^2 = 𝔼 y, ∑ ξ ∈ P, H y ξ ^2 := by
  rw [band,sum_product,expect_sum_comm]
  simp only [fourier,Gowers.parseval,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma smooth_hat (w : ZMod p → ℝ) (H : ZMod p → ZMod p → ℝ) (ξ u : ZMod p) :
    fourier (smooth w H) ξ u = (𝔼 z, (w z:ℂ) * chi u z) * fourier H ξ u := by
  unfold fourier smooth
  rw [hat]
  simp only [Complex.ofReal_expect,Complex.ofReal_mul,expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  have he := shift (fun y => (H y ξ:ℂ)) z u
  rw [hat] at he
  rw [mul_assoc, mul_comm (chi u z),←he,mul_expect]
  exact expect_congr rfl fun y _ => mul_assoc _ _ _

lemma test (P : Finset (ZMod p)) (w : ZMod p → ℝ)
    (hw : ∀ ξ ∈ P-P, 1/2 ≤ ‖𝔼 y, (w y:ℂ) * chi ξ y‖)
    (H D : ZMod p → ZMod p → ℝ)
    (hs : ∀ ξ u, u ∉ P-P → fourier D ξ u = 0)
    (hd : ∀ y, ∑ ξ ∈ P, (D y ξ)^2 ≤ 1) :
    pairing P H D ^2 ≤ 4 * (𝔼 y, ∑ ξ ∈ P, smooth w H y ξ ^ 2) := by
  let a := fun z : ZMod p × ZMod p => ‖fourier (smooth w H) z.1 z.2‖
  let b := fun z : ZMod p × ZMod p => ‖fourier D z.1 z.2‖
  have hb : ∑ z ∈ band P, (b z)^2 ≤ 1 :=
    (norm_eq P D).trans_le (expect_le univ_nonempty fun y _ => hd y)
  have hv : |pairing P H D| ≤ 2*∑ z ∈ band P, a z * b z := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,pairing_eq,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    rintro ⟨ξ,u⟩ _
    dsimp only [a,b]
    rw [norm_mul,Complex.norm_conj]
    by_cases h : u ∈ P-P
    · rw [smooth_hat,norm_mul,←mul_assoc,←mul_assoc]
      have he : 1 ≤ 2 * ‖𝔼 y, (w y:ℂ)*chi u y‖ := by linarith only [hw u h]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) he) (norm_nonneg _)
    · simp [hs _ _ h]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,mul_pow] at hsq
  have hc := (sum_mul_sq_le_sq_mul_sq (band P) a b).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hb)
  change (∑ z ∈ band P, a z * b z)^2 ≤ ∑ z ∈ band P, ‖fourier (smooth w H) z.1 z.2‖^2 at hc
  rw [norm_eq] at hc
  linarith only [hsq,hc]

end Cluster
end Cyclic.Orders.Flag
end
