import U3PartnersDecision
import U3PartnersSelect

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

def cost (a b : ℕ) := 7*a + retain a b + 2 + 8*b + 3

lemma density {a n : ℕ} (h : (p:ℝ)/2^(a*n) ≤ len D) : 1/2^(a*n) ≤ mass D := by
  rw [mass,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),one_div,inv_mul_eq_div]
  exact h

lemma bound_success {a b n : ℕ} (hn : 2 ≤ n)
    {β δ w r s u : ℝ} (hb : 0 < β) (hd : 1/2^(a*n) ≤ δ) (hu : 0 ≤ u)
    (h₁ : β ≤ 2^(retain a b*n)*w)
    (h₂ : w*δ^2 ≤ 4*(β*s)) (h₃ : s ≤ r*u) (h₄ : r ≤ ((2:ℝ)^(a*n))^5) :
    1/2^(cost a b*n) ≤ u := by
  have h₅ : δ^2 ≤ 2^(retain a b*n)*(4*s) := by
    apply le_of_mul_le_mul_left _ hb
    apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg δ)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^(retain a b*n))).trans_eq (by ring)
  have h₆ := h₃.trans (mul_le_mul_of_nonneg_right h₄ hu)
  have h₇ := ((pow_le_pow_left₀ (by positivity) hd 2).trans h₅).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 4))
      (by positivity))
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at h₇
  rw [div_le_iff₀ (by positivity)]
  apply h₇.trans
  rw [show 2^(retain a b*n)*(4*((2^(a*n))^5*u))*(2^(a*n))^2 =
    u*(2^(retain a b*n)*(2:ℝ)^2*(2^(a*n))^5*(2^(a*n))^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold cost
  ring_nf
  omega

lemma cost_lip (hn : 2 ≤ n) (a b : ℕ) : 8*(b*n)+3 ≤ cost a b*n := by
  unfold cost
  ring_nf
  omega

theorem predict {θ : ℕ → ℕ} (hfreq : Selection (freqCost a) b θ)
    (hn : 2 ≤ n) (hp : p.Prime) (ht : θ n < p)
    (hD : (p:ℝ)/2^(a*n) ≤ len D) (hsize : len (D.image f) ≤ 2^(a*n^2))
    (hd : len (graph D f + graph D f) ≤ 2^(a*n)*len D) :
    ∃ d ≤ cost a b*n, ∃ (γ : Fin d → ZMod p) (ν : ZMod p → V → ℝ),
      Good (cost a b*n) D f γ ν := by
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr hp.pos
  have hne : D.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) hD))
  obtain ⟨E,hE,hm,hE',hR,huse⟩ := useful_shifts hne hd
  obtain ⟨d,hdb,γ,T,hbox,hw⟩ := selected hfreq hn hp ht hE (fibre_density hD hsize hm) hE'
  let k := kernel γ (scale (b*n))
  let w := autocorrR k
  have hk := kernel_nn γ (scale_pos (b*n))
  have hnw : ∀ t, 0 ≤ w t := ac_nn hk
  have hwmean : (𝔼 t, w t) = 1 := by
    unfold w
    rw [autocorr_mass,
      show (𝔼 t, k t) = 1 from kernel_mean γ (scale_pos (b*n)),one_pow]
  obtain ⟨x₀,hx₀⟩ := hne
  have hv := mem_image_of_mem f hx₀
  have hr : (useful D f).Nonempty :=
    ⟨_,huse x₀ hx₀ x₀ hx₀ (by
      obtain ⟨e,he⟩ := hE
      simpa using sub_mem_sub he he)⟩
  have hbudget := cost_lip hn a b
  let ν := decideAt w (useful D f) (D.image f) (f x₀) f
  refine ⟨d,by omega,γ,ν,decision_nn hnw _ _ _ _,decision_total hwmean hr hv _,?_,?_⟩
  · have hu : 0 ≤ 𝔼 x, if x ∈ D then ν x (f x) else 0 := by
      apply expect_nonneg
      intro x _
      split
      · exact decision_nn hnw _ _ _ _ _ _
      · exact le_rfl
    exact bound_success hn (mass_pos hE) (density hD) hu hw (both_ends D E hdb hbox)
      (decision_lower hnw huse _) hR
  · intro x y r hr' he
    exact (decision_lip (smooth_weights γ hdb) hr hv f x y).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hbudget) (radius_le hr' he)
        (norm_nonneg _) (by positivity))

theorem prediction (h : Denom.FrequencyTheorem) : Statement := by
  intro a
  obtain ⟨b,θ,hfreq⟩ := obtain_selection h (freqCost a)
  exact ⟨cost a b,θ,fun hn hp ht _ _ hD hs hd => predict hfreq hn hp ht hD hs hd⟩

#print axioms predict
#print axioms prediction

end Cyclic.U3.Predict
end
