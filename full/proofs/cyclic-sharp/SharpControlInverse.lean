import SharpControlPowers

/-! A lower Lipschitz bound near the identity. Detection of integral
points already excludes a kernel in the punctured half-unit ball. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

lemma positive_minimum {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ f x := by
  by_cases he : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn he hf.continuousOn
    exact ⟨_,h x hx,fun _ hy => hmin hy⟩
  exact ⟨1,zero_lt_one,fun x hx => (he ⟨x,hx⟩).elim⟩

lemma annulus (hc : Continuous φ) (hd : ∀ x, integral (φ x) → integral x)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ 1/2 → a ≤ ‖φ x‖ := by
  let K := Metric.closedBall (0 : Vec d) (1/2) ∩ {x | r ≤ ‖x‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hp (x : Vec d) (hx : x ∈ K) : 0 < ‖φ x‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h1 : ‖x‖ ≤ 1/2 := by simpa [Metric.mem_closedBall] using hx.1
    have hx' := integral_small (hd x (by rw [h];exact integral_zero)) (by linarith)
    have h2 : r ≤ ‖x‖ := hx.2
    rw [hx',norm_zero] at h2
    exact hr.not_ge h2
  obtain ⟨a,ha,hmin⟩ := positive_minimum hK hc.norm hp
  exact ⟨min a 1,lt_min ha zero_lt_one,min_le_right _ _,fun x hx hx' =>
    (min_le_left _ _).trans (hmin x ⟨by simpa [Metric.mem_closedBall] using hx',hx⟩)⟩

theorem Filtered.local_inverse (h : Filtered G J φ) (hc : Continuous φ)
    (hd : ∀ x, integral (φ x) → integral x) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ x, ‖x‖ ≤ r → ‖x‖ ≤ K * ‖φ x‖ := by
  obtain ⟨C,hC⟩ := G.stepBound_exists
  obtain ⟨D,hD⟩ := J.stepBound_exists
  have hC' := hC.pos
  have hD' := hD.pos
  let r := 1 / (2 * (1+C))
  have hr : 0 < r := by unfold r; positivity
  have hs : r+C*r ≤ 1/2 := by
    unfold r
    field_simp
    exact le_rfl
  obtain ⟨a,ha,ha',hm⟩ := annulus hc hd hr
  have hb := bound_nonneg hC'.le 4
  refine ⟨r,bound C 4 * D / a,hr,by positivity,fun x hx => ?_⟩
  by_cases h0 : x = 0
  · rw [h0,norm_zero]; positivity
  obtain ⟨n,hn,hn',hb'⟩ := exit hC hr hs hx h0
  have he : a ≤ D*(n*‖φ x‖) := by
    rcases le_total (D*(n*‖φ x‖)) 1 with hl|hl
    · have ht := hm _ hn hn'
      rw [h.pow] at ht
      exact ht.trans (hD.short (pow_chain J (φ x) n) hl)
    exact ha'.trans hl
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  calc
    _ ≤ ‖x‖ * (D*(n*‖φ x‖)) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = (n*‖x‖) * D * ‖φ x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hD'.le) (norm_nonneg _)

#print axioms Filtered.local_inverse
end Cyclic.Sharp.Transfer
