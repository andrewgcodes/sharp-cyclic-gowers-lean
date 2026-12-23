import GowersChoice
import GowersRates

/-! One graph selected against a real test, with a positive approximant. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {K : ℝ} {C n : ℕ} {D : DistFn p (d+1) → Prop}

theorem selector_lower {f : ZMod p → ℝ} (i : Fin (d+1)) (U : X p d → Prop)
    (ξ : X p d → ZMod p) (V : X p (d+1) → ℝ) (hK : 2 ≤ K)
    (hu : rate K (graphExp n*C) ≤ Cube.pr U)
    (hm : ∀ a, U a → rate K (graphExp n) ≤ freqMass f a (ξ a) ∧
      rate K (graphExp n) ≤ coeff (V ∘ axis i a) (ξ a)) :
    rate K (selExp C n) ≤ ip (selected i f U ξ) V := by
  rw [selExp, Nat.mul_add, rate_mul, rate_pow _ _ 2, selected_ip]
  apply le_trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [pr_expect, expect_mul]
  refine expect_le_expect fun a _ => ?_
  by_cases h : U a
  · simp only [if_pos h, one_mul, sq]
    have hs := (rate_pos hK (graphExp n)).le
    exact mul_le_mul (hm a h).1 (hm a h).2 hs (hs.trans (hm a h).1)
  · simp [h]

theorem Setup.select (h : Setup p d D K C J L) (i : Fin (d+1)) {f : ZMod p → ℝ}
    (hf : unit f) {V : X p (d+1) → ℝ} (hV : unit V) (hn : n ≤ lastExp C)
    (hv : rate K n ≤ ip (S f) V) :
    ∃ (U : X p d → Prop) (ξ : X p d → ZMod p) (P : Panel p (d+1)),
      Panel.Good D J L P ∧ rate K (selExp C n) ≤ ip (selected i f U ξ) V ∧
      err (selected i f U ξ) (op P.W (regularizer K C J) i (selected i f U ξ)) ≤
        rate K (errorExp C) ^ 2 := by
  have hq := rate_pos h.base (graphExp n)
  have hq1 : graphExp n ≤ maxGraph C := by unfold graphExp maxGraph; unfold graphExp; omega
  obtain ⟨A,ξ,hA,hξ⟩ := choose_graph i hf hV (rate_pos h.base n) hv
  have ha := (graph_rate' h.base n).trans hA
  have hm : ∀ a, A a → rate K (graphExp n) ≤ freqMass f a (ξ a) :=
    fun a ha' => (graph_rate h.base n).trans (hξ a ha').1
  obtain ⟨_,g₀,_,hg,he,hc⟩ := frequency_lift hf h.low h.high hq
    ((Cube.le_pr _ _).mp ha) hm (h.large_enough hq1)
  obtain ⟨U,ρ,hU,hu,hρ,hc'⟩ := h.describe i _ (by unfold graphExp; omega) hq1 A ξ g₀ hg he hc
  obtain ⟨W,hJ,hd,hl⟩ := h.partition ρ hρ
  refine ⟨U,ξ,⟨ρ,W⟩,⟨hρ,hJ,hl⟩,selector_lower i U ξ V h.base hu ?_,?_⟩
  · intro a ha'
    refine ⟨hm a (hU _ ha'),?_⟩
    exact (graph_rate' h.base _).trans ((by linarith [rate_pos h.base n] :
      rate K n / 4 ≤ rate K n / 2).trans (hξ a (hU _ ha')).2)
  · apply op_smooth W i _ h.tau (rate_pos h.base _).le _ (selected_unit i hf U ξ)
    · intro a t u j ht hu'
      rw [selected_axis, selected_axis]
      by_cases ha' : U a
      · rw [if_pos ha', if_pos ha', ← mul_sub, abs_mul, abs_of_nonneg (mass_nn _ _ _)]
        apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mass_le hf _ _))
        exact (hc' a ha' t u).trans (hd _ _ j ht hu')
      · simp [ha']
        exact (half_pos (rate_pos h.base _)).le
    · apply le_trans (mul_le_mul_of_nonneg_right hJ h.tau.le)
      have hJ' : 0 < J := by linarith [h.count]
      unfold regularizer
      field_simp
      exact le_rfl

theorem Setup.middle (h : Setup p d D K C J L) (i : Fin (d+1)) {f : ZMod p → ℝ}
    (hf : unit f) (hs : rate K 1 ≤ energy (S (d := d+1) f)) :
    ∃ P : Panel p (d+1), Panel.Good D J L P ∧
      rate K (middleExp C) ≤ ip (S f) (op P.W (regularizer K C J) i (S f)) := by
  obtain ⟨h1,h2,h3,h4⟩ := exp_order C
  obtain ⟨U,ξ,P,hP,hs',he⟩ := h.select i hf (S_unit hf) (h1.trans h2)
    (by rwa [ip_self])
  let F := selected i f U ξ
  let T := op P.W (regularizer K C J) i
  have herr := ip_error (S_unit hf) he (rate_pos h.base _).le
  rw [ip_comm _ (selected _ _ _ _), op_symmetric] at herr
  have hr := rate_mono h.base (h4.trans (h2.trans h3))
  have hl : rate K (selExp C 1) / 2 ≤ ip F (T (S f)) := by
    unfold F T
    linarith only [hs', herr, hr, error_rate h.base C, rate_pos h.base (pairExp C)]
  refine ⟨P,hP,?_⟩
  apply le_trans (middle_rate h.base _)
  apply le_trans (pow_le_pow_left₀ (half_pos (rate_pos h.base _)).le hl 2)
  exact (ip_sq (selected_unit _ hf _ _) _).trans (op_positive _ _ _ h.tau)

#print axioms Setup.select
#print axioms Setup.middle
end Cyclic.Gowers.Glue
