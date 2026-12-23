import U3PartnersTent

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

open Cyclic.Gowers (norm_chi chi_zero chi_add chi_neg)

lemma chi_comm (x y : ZMod p) : chi x y = chi y x := by rw [chi,chi,mul_comm]

lemma dist_add (x y z : ZMod p) :
    ‖chi x (y+z)-1‖ ≤ ‖chi x y-1‖ + ‖chi x z-1‖ := by
  have h := norm_sub_le (chi x (y+z)-chi x y) (1-chi x y)
  rw [sub_sub_sub_cancel_right,chi_add,← mul_sub_one,norm_mul,norm_chi,one_mul,norm_sub_rev 1,
    add_comm] at h
  rwa [chi_add]

lemma dist_nat (x y : ZMod p) (m : ℕ) :
    ‖chi x (m • y) - 1‖ ≤ m * ‖chi x y - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (dist_add _ _ _).trans (add_le_add ih le_rfl)

lemma dist_int (x y : ZMod p) (z : ℤ) :
    ‖chi x (z • y)-1‖ ≤ (z.natAbs:ℝ) * ‖chi x y - 1‖ := by
  rcases z with z|z
  · simpa only [Int.ofNat_eq_natCast,natCast_zsmul,Int.natAbs_natCast] using dist_nat x y z
  · have h (u : ℂ) : ‖conj u - 1‖ = ‖u-1‖ := by simpa using Complex.norm_conj (u-1)
    rw [Int.negSucc_eq,neg_smul,chi_neg,h]
    simpa only [← Nat.cast_succ,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast] using dist_nat x y (z+1)

lemma dist_sum {I : Type} (x : ZMod p) (z : I → ZMod p) (S : Finset I) :
    ‖chi x (∑ i ∈ S, z i)-1‖ ≤ ∑ i ∈ S, ‖chi x (z i)-1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (dist_add _ _ _).trans (add_le_add le_rfl ih)

def scale (b : ℕ) := 1/(2:ℝ)^(b+b+1)
lemma scale_pos (b : ℕ) : 0 < scale b := by unfold scale; positivity

lemma small_phase {t x : ZMod p} (hd : d ≤ b) (ht : InBox b γ t)
    (hx : radius γ x < scale b) : ‖chi t x - 1‖ ≤ 1/2 := by
  obtain ⟨z,hz,rfl⟩ := ht
  rw [chi_comm]
  apply (dist_sum _ _ _).trans
  have h (i : Fin d) : ‖chi x (z i • γ i)-1‖ ≤ (2:ℝ)^b * scale b := by
    apply (dist_int _ _ _).trans
    rw [chi_comm]
    exact mul_le_mul (by exact_mod_cast hz i)
      ((norm_le_pi_norm (diff γ x) i).trans hx.le) (norm_nonneg _) (by positivity)
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h' : (d:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  have hp := scale_pos b
  apply (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 2^b*scale b)).trans_eq
  rw [scale,pow_succ,pow_add]
  field_simp

lemma kernel_fourier {t : ZMod p} (hd : d ≤ b) (ht : InBox b γ t) :
    1/4 ≤ Gowers.spectrum (kernel γ (scale b)) t := by
  let k := kernel γ (scale b)
  have hk (x) : 0 ≤ k x := kernel_nn γ (scale_pos b) x
  have hu : (𝔼 x, k x) = 1 := kernel_mean γ (scale_pos b)
  let F := fun x => (k x:ℂ) * conj (chi t x)
  have h (x) : ‖F x - (k x:ℂ)‖ ≤ k x * (1/2) := by
    rcases lt_or_ge (radius γ x) (scale b) with hx|hx
    · have hc : ‖conj (chi t x)-1‖ ≤ 1/2 := by
        simpa only [map_sub,map_one,Complex.norm_conj] using
          (show ‖conj (chi t x-1)‖ ≤ 1/2 by
            rw [Complex.norm_conj]; exact small_phase hd ht hx)
      dsimp only [F]
      rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hk x)]
      exact mul_le_mul_of_nonneg_left hc (hk x)
    · simp [F,k,kernel_zero hx]
  have h' := (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le_expect (s := univ) (fun x _ => h x))
  rw [expect_sub_distrib,← Complex.ofReal_expect,← expect_mul,hu,one_mul,Complex.ofReal_one] at h'
  have h₁ := (abs_norm_sub_norm_le (𝔼 x, F x) (1:ℂ)).trans h'
  rw [norm_one,abs_le] at h₁
  change 1/4 ≤ ‖𝔼 x, F x‖^2
  nlinarith [h₁.1]

#print axioms small_phase
#print axioms kernel_fourier


lemma Smooth.autocorr {k : ZMod p → ℝ} {L : ℝ} (hs : Smooth γ L k)
    (hk : ∀ t, 0 ≤ k t) (hu : (𝔼 t, k t) = 1) : Smooth γ L (autocorrR k) := by
  intro x y
  have h (u : ZMod p) : |autocorrR k (x-u)-autocorrR k (y-u)| ≤
      𝔼 t, k t * |k (t+x-u)-k (t+y-u)| := by
    simp only [autocorrR,← expect_sub_distrib,← mul_sub,← add_sub_assoc]
    apply (abs_expect_le _ _).trans
    exact expect_le_expect fun t _ => by rw [abs_mul,abs_of_nonneg (hk _)]
  apply (expect_le_expect (fun u _ => h u)).trans
  rw [expect_comm]
  have h₁ (t) : (𝔼 u, k t * |k (t+x-u)-k (t+y-u)|) ≤ k t * (L*radius γ (x-y)) := by
    rw [← mul_expect]
    apply mul_le_mul_of_nonneg_left _ (hk _)
    simpa only [add_sub_add_left_eq_sub] using hs (t+x) (t+y)
  exact (expect_le_expect (fun t _ => h₁ t)).trans_eq (by rw [← expect_mul,hu,one_mul])

theorem smooth_weights (γ : Fin d → ZMod p) (hd : d ≤ b) :
    Smooth γ (2^(8*b+3)) (autocorrR (kernel γ (scale b))) := by
  have h := (smooth_kernel γ (scale_pos b)).autocorr
    (kernel_nn γ (scale_pos b)) (kernel_mean γ (scale_pos b))
  have hl : 4*(64:ℝ)^d / scale b ≤ 2^(8*b+3) := by
    rw [scale,one_div,div_inv_eq_mul,show (4:ℝ)=2^2 by norm_num,show (64:ℝ)=2^6 by norm_num,
      ← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact fun x y => (h x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

#print axioms smooth_weights

end Cyclic.U3.Predict
end
