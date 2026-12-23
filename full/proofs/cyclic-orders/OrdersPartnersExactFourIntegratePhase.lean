import OrdersPartnersExactFourIntegrateAlgebra
import OrdersFibreExactFourMassReturn
import OrdersCoefficientsExactFourTest

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Integration
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)
open ProductKernel (eps_antitone shift_bits)
open Control.Period (phase_norm)
variable {p d r L M n a : ℕ}
variable {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℤ}

open Skew (left right total)
variable [NeZero p] {f : ZMod p → ℂ} {δ : ℝ}

/-- The sign agrees with delta z f y = f y * conj (f (y+z)). -/
def twist (A : Fin r → ZMod p) (b : Fin r → ℤ) (f : ZMod p → ℂ) (y : ZMod p) :=
  f (2*y) * e (2*Q A b y)

omit [NeZero p] in
lemma twist_bdd (hf : Bdd f) : Bdd (twist A b f) := by
  intro x
  rw [twist,norm_mul,phase_norm,mul_one]
  exact hf _

lemma cross (hu : Skew.Contains U A b) (z y : ZMod p)
    (hy : ∀ i, center (U i*(y+z)) = center (U i*y)+center (U i*z)) :
    Q A b (y+z) = Q A b y + Q A b z + linear A b z y + error A b z y := by
  have hg : center (y+z) = center y + center z := by
    obtain ⟨i,hi⟩ := hu.one
    simpa only [hi,one_mul] using hy i
  have hf (i) : center (A i*(y+z)) = center (A i*y)+center (A i*z) := by
    obtain ⟨j,hj⟩ := hu.freqs i
    simpa only [hj] using hy j
  have hb : center z * (∑ i, (b i:ℝ)*center (A i*y)) =
      (∑ i, (Skew.carry (b i) z:ℝ)*center (A i*y)) +
      ∑ i, center ((b i : ZMod p)*z)*center (A i*y) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [center_product]
    ring
  simp only [Q,hg,hf]
  simp only [mul_add,sum_add_distrib,add_mul]
  rw [hb,total_expansion A b z]
  unfold linear error
  ring

omit [NeZero p] in
lemma error_le (hu : Skew.Contains U A b) {z : ZMod p} (hz : Bohr U δ z)
    (y : ZMod p) : |error A b z y| ≤ (r+1:ℝ)*δ := by
  have h (v) (hv : v ∈ Set.range U) (x : ZMod p) :
      |center (v*z) * center x| ≤ δ := by
    obtain ⟨i,rfl⟩ := hv
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((center_bound _).trans (by norm_num))).trans (hz i)
  apply (abs_add_le _ _).trans
  rw [add_mul,one_mul]
  refine add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) (h _ hu.sum _)
  exact (sum_le_sum (s := univ) (fun i _ => h _ (hu.coeffs i) (A i*y))).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

lemma derivative (hu : Skew.Contains U A b) {z : ZMod p} (hz : Bohr U δ z)
    (hδ : δ ≤ 1/8) (he : left A b z = right A b z) (α y : ZMod p)
    (hy : ∀ i, center (U i*(y+z)) = center (U i*y)+center (U i*z)) :
    e (2*Q A b z) * (delta z (twist A b f) y * conj (chi (2*α) y)) =
      (delta (2*z) f (2*y) * conj (chi (left A b (2*z) + α) (2*y))) *
        e (-(2*error A b z y)) := by
  have ht : chi (left A b (2*z) + α) (2*y) =
      (e (linear A b z y) * e (linear A b z y)) * chi (2*α) y := by
    rw [e_linear,← he,left_double hu hz hδ, Spectral.chi_plus _ α,
      two_mul (left A b z),two_mul y,chi_add,chi_add α,two_mul α,Spectral.chi_plus,Spectral.chi_plus α]
  have hp : e (2*Q A b z) * e (2*Q A b y) * conj (e (2*Q A b (y+z))) =
      conj (e (linear A b z y)*e (linear A b z y)) * e (-(2*error A b z y)) := by
    rw [← phase_sum,← e_neg,← phase_sum,← phase_sum,← e_neg,← phase_sum]
    rw [cross hu z y hy]
    ring_nf
  rw [ht,delta,twist,twist,delta,mul_add (2:ZMod p) y z,
    map_mul, map_mul _ (_*_) (chi (2*α) y)]
  linear_combination (f (2*y) * conj (f (2*y+2*z)) * conj (chi (2*α) y)) * hp

#print axioms derivative

end Cyclic.Orders.NearFour.Exact.Integration
end
