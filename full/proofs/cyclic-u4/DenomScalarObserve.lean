import DenomScalarWeights

/-! Choose one additive real observation. Large values are understood
modulo integers. Only the rank and the number of tested combinations
matter for the scale. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


theorem light_sample {X Y : Type} (S : Finset X) (T : Finset Y)
    (w : ι → ℝ) (A : X → ι → ℝ) (B : Y → ι → ℝ)
    (hw : 0 < ∑ t, w t)
    (ha : ∀ i t, 0 ≤ A i t) (hb : ∀ j t, 0 ≤ B j t)
    {a b : ℝ} (ha' : ∀ i ∈ S, (∑ t, A i t) ≤ a)
    (hb' : ∀ j ∈ T, (∑ t, B j t) ≤ b)
    (hs : S.card*a ≤ (∑ t, w t)/4) (ht : T.card*b ≤ (∑ t, w t)/4) :
    ∃ t, 0 < w t ∧ (∀ i ∈ S, A i t < w t) ∧ ∀ j ∈ T, B j t < w t := by
  let F := fun t => ∑ i ∈ S, A i t
  let G := fun t => ∑ j ∈ T, B j t
  have h₁ : (∑ t, F t) ≤ (∑ t, w t)/4 := by
    unfold F
    rw [sum_comm]
    apply (sum_le_sum ha').trans
    rwa [sum_const,nsmul_eq_mul]
  have h₂ : (∑ t, G t) ≤ (∑ t, w t)/4 := by
    unfold G
    rw [sum_comm]
    apply (sum_le_sum hb').trans
    rwa [sum_const,nsmul_eq_mul]
  have hh : ∃ t, F t + G t < w t := by
    by_contra! h
    have h₃ := sum_le_sum (s := univ) (fun t _ => h t)
    rw [sum_add_distrib] at h₃
    linarith only [h₁,h₂,h₃,hw]
  obtain ⟨t,ht⟩ := hh
  have hf : 0 ≤ F t := sum_nonneg fun i _ => ha i t
  have hg : 0 ≤ G t := sum_nonneg fun j _ => hb j t
  refine ⟨t,(add_nonneg hf hg).trans_lt ht,?_,?_⟩
  · exact fun i hi => (single_le_sum (f := fun j => A j t) (fun j _ => ha j t) hi).trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_right hg) ht)
  · exact fun j hj => (single_le_sum (f := fun i => B i t) (fun i _ => hb i t) hj).trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_left hf) ht)

theorem small_of_light {x w τ : ℝ} (hw : 0 < w) (ht : 0 < τ)
    (h : τ^2 * (w * ‖phase x - 1‖^2) < w) :
    |x - round x| ≤ 1/τ := by
  have hh : w * (τ * ‖phase x - 1‖)^2 < w * 1 := by
    rw [mul_one,mul_pow,mul_left_comm]
    exact h
  have h₁ := (mul_lt_mul_iff_right₀ hw).mp hh
  have h₂ : τ * ‖phase x - 1‖ ≤ 1 := by nlinarith only [h₁]
  rw [le_div_iff₀ ht,mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (by linarith only [chord_lower x, abs_nonneg (x-round x)] :
      |x-round x| ≤ ‖phase x-1‖) ht.le).trans h₂

theorem far_of_light {x w : ℝ} (hw : 0 < w) (hk : 0 < k)
    (h : (4/(k:ℝ)^2) * (w * kernel k x) < w)
    {z : ℤ} (hz : |x-z| ≤ 1/(16*k)) : False := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  apply h.not_ge
  calc
    w = (4/(k:ℝ)^2) * (w * ((k:ℝ)^2/4)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (kernel_peak hk hz) hw.le) (by positivity)

theorem observe [Module ℚ V] (P : Fin d → V) (R : Finset V) (b k : ℕ)
    (τ : ℝ) (ht : 0 < τ) (hk : 0 < k)
    (hd : 16*d*τ^2 ≤ ((2^b:ℕ):ℝ)) (hr : 16*R.card ≤ k) :
    ∃ φ : Character V, (∀ i, |φ (P i)-round (φ (P i))| ≤ 1/τ) ∧
      ∀ v ∈ R, ∀ z : ℤ, |φ v-z| ≤ 1/(16*k) → Resolves P (b+d) k v := by
  obtain ⟨ι,inst,χ,hm,ha,hb⟩ := moments P b k R
  let T := R.filter fun v => ¬ Resolves P (b+d) k v
  let w := fun t => wt P (2^b) univ (χ t)
  let m := mass χ P (2^b)
  let L : ℝ := ((2^b:ℕ):ℝ)
  let A := fun i t => τ^2 * (w t * ‖phase (χ t (P i))-1‖^2)
  let B := fun v t => (4/(k:ℝ)^2) * (w t * kernel k (χ t v))
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hL : 0 < L := by unfold L; positivity
  have hw (t) : 0 ≤ w t := wt_nonneg _ _ _ _
  have hA (i) (_ : i ∈ (univ : Finset (Fin d))) : (∑ t, A i t) ≤ τ^2 * (4*m/L) := by
    unfold A
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ hL,mul_comm]
    exact ha i
  have hB (v) (hv : v ∈ T) : (∑ t, B v t) ≤ 4/(k:ℝ)^2 * (k*m) := by
    obtain ⟨hv,hn⟩ := mem_filter.mp hv
    unfold B w
    rw [← mul_sum,hb v hv hn]
  have h₁ : (univ : Finset (Fin d)).card * (τ^2 * (4*m/L)) ≤ m/4 := by
    rw [card_univ,Fintype.card_fin]
    have h : 16*d*τ^2 ≤ L := hd
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ m from hm.le)
    field_simp
    linarith only [h']
  have h₂ : T.card * (4/(k:ℝ)^2 * (k*m)) ≤ m/4 := by
    have h : 16*(T.card:ℝ) ≤ k := by
      exact_mod_cast (Nat.mul_le_mul_left 16 (card_filter_le _ _)).trans hr
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ m from hm.le)
    field_simp
    linarith only [h']
  obtain ⟨t,hp',hA',hB'⟩ := light_sample univ T w A B hm
    (fun _ t => mul_nonneg (sq_nonneg _) (mul_nonneg (hw t) (sq_nonneg _)))
    (fun _ t => mul_nonneg (by positivity) (mul_nonneg (hw t) (kernel_nonneg _ _)))
    hA hB h₁ h₂
  refine ⟨χ t,fun i => small_of_light hp' ht (hA' i (mem_univ _)),?_⟩
  intro v hv z hz
  by_contra hn
  exact far_of_light hp' hk (hB' v (mem_filter.mpr ⟨hv,hn⟩)) hz

#print axioms observe

end Cyclic.Denom.Scalar
end
