import U3PartnersKernel

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

open Gowers (autocorrR_cast autocorr_expansion autocorrR_chi spectrum_nonneg spectrum_even)

lemma triple_identity (f g k : ZMod p → ℝ) :
    (𝔼 t, autocorrR f t * autocorrR g t * autocorrR k t) =
      ∑ i, ∑ j, Gowers.spectrum g i * Gowers.spectrum k j * Gowers.spectrum f (i+j) := by
  apply Complex.ofReal_inj.mp
  have expand (g : ZMod p → ℝ) (t) :
      (autocorrR g t : ℂ) = ∑ i, (Gowers.spectrum g i:ℂ) * chi i t := by
    rw [autocorrR_cast,autocorr_expansion]
    rfl
  have eq (t i j : ZMod p) :
      (autocorrR f t:ℂ) * ((Gowers.spectrum g i:ℂ) * chi i t) *
        ((Gowers.spectrum k j:ℂ) * chi j t) =
      (Gowers.spectrum g i:ℂ) * (Gowers.spectrum k j:ℂ) *
        ((autocorrR f t:ℂ) * chi (i+j) t) := by
    rw [chi_comm (i+j),Gowers.chi_add,chi_comm t i,chi_comm t j]
    ring
  simp only [Complex.ofReal_expect,Complex.ofReal_mul,Complex.ofReal_sum,expand g,expand k,
    mul_sum,sum_mul,eq,expect_sum_comm,← mul_expect,autocorrR_chi]
  rw [sum_comm]

lemma triple_pos (D E : Finset (ZMod p)) (k : ZMod p → ℝ) (T : Finset (ZMod p)) :
    (∑ i ∈ T, power E i * Gowers.spectrum k i * (mass D)^2) ≤
      𝔼 t, autocorrR (ind D) t * autocorrR (ind E) t * autocorrR k t := by
  rw [triple_identity]
  have hz : Gowers.spectrum (ind D) 0 = (mass D)^2 := by
    have h (x : ZMod p) : chi 0 x = 1 := by rw [chi_comm,Gowers.chi_zero]
    simp only [Gowers.spectrum,hat,h,map_one,mul_one,← Complex.ofReal_expect,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,ind_mass]
  have hnn (i j) : 0 ≤ Gowers.spectrum (ind E) i * Gowers.spectrum k j *
      Gowers.spectrum (ind D) (i+j) :=
    mul_nonneg (mul_nonneg (spectrum_nonneg _ _) (spectrum_nonneg _ _)) (spectrum_nonneg _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ =>
    sum_nonneg (fun j _ => hnn i j)))
  apply sum_le_sum
  intro i _
  have h := single_le_sum (s := univ) (f := fun j =>
    Gowers.spectrum (ind E) i * Gowers.spectrum k j * Gowers.spectrum (ind D) (i+j))
    (fun j _ => hnn i j) (mem_univ (-i))
  rw [add_neg_cancel,hz,spectrum_even] at h
  exact h

def usefulMass (D E : Finset (ZMod p)) (w : ZMod p → ℝ) :=
  𝔼 t, autocorrR (ind D) t * ind (E-E) t * w t

theorem both_ends (D E : Finset (ZMod p)) (hd : d ≤ b)
    (hT : ∀ x ∈ T, InBox b γ x) :
    weight E T * (mass D)^2 ≤
      4 * (mass E * usefulMass D E (autocorrR (kernel γ (scale b)))) := by
  let k := kernel γ (scale b)
  have hk := kernel_nn γ (scale_pos b)
  have hc : (𝔼 t, autocorrR (ind D) t * autocorrR (ind E) t * autocorrR k t) ≤
      mass E * usefulMass D E (autocorrR k) := by
    rw [usefulMass,mul_expect]
    apply expect_le_expect
    intro x _
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ac_le E x)
      (ac_nn (ind_nn D) x)) (ac_nn hk x)).trans_eq
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left ((triple_pos D E k T).trans hc)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [weight,sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  have hu : 1 ≤ 4*Gowers.spectrum k i := by
    have h : 1/4 ≤ Gowers.spectrum k i := kernel_fourier hd (hT i hi)
    linarith
  apply (le_mul_of_one_le_left (mul_nonneg (spectrum_nonneg _ _) (sq_nonneg _)) hu).trans_eq
  unfold power
  ring

#print axioms triple_identity
#print axioms both_ends

end Cyclic.U3.Predict
end
