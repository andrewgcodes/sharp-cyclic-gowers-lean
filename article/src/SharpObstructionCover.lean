import SharpObstructionDefs
import SharpBalanceCover
import SharpNetworkCountsReadout
import SharpDenomBalance

/-! Uniformity in all tests of fixed dimension, height and Lipschitz
bound. An arbitrary initial point of a polynomial morphism is absorbed
in a compact family of left translates. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Metric Finset
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ}

lemma lipschitz_cover (G : Model d) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Regular.Readout G), ∀ f : G.Space → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → LipschitzWith L f →
      ∃ g ∈ S, ∀ x, ‖f x - g x‖ ≤ ε := by
  let b : ℝ := L + 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨S,_,h⟩ := Balance.finite_cover (X := G.Space) (show 0 < ε/b by positivity)
  refine ⟨S.image (fun g => (b:ℂ) • g),?_⟩
  intro f hf hl
  let F : Regular.Readout G := ⟨fun x => (b:ℂ)⁻¹ * f x,
    continuous_const.mul hl.continuous⟩
  have hu (x) : ‖F x‖ ≤ 1 := by
    change ‖(b:ℂ)⁻¹ * f x‖ ≤ _
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le,
      inv_mul_le_iff₀ hb,mul_one]
    exact (hf x).trans (by unfold b; linarith [L.coe_nonneg])
  have hF : LipschitzWith 1 F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist ((b:ℂ)⁻¹ * f x) ((b:ℂ)⁻¹ * f y) ≤ _
    rw [dist_eq_norm_sub,← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le,
      ← dist_eq_norm_sub,NNReal.coe_one,one_mul,inv_mul_le_iff₀ hb]
    exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (by unfold b; linarith) dist_nonneg)
  obtain ⟨g,hg,ha⟩ := h F hu hF
  refine ⟨_,mem_image_of_mem _ hg,fun x => ?_⟩
  have hid : f x - (b:ℂ) * g x = (b:ℂ)*(F x - g x) := by
    change f x - (b:ℂ) * g x = (b:ℂ)*((b:ℂ)⁻¹ * f x - g x)
    rw [mul_sub,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hb.ne')]
  change ‖f x - (b:ℂ) * g x‖ ≤ _
  rw [hid,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le]
  exact (le_div_iff₀' hb).mp (ha x)

lemma translated_cover (G : Model d) (F : Regular.Readout G) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Regular.Readout G), ∀ a ∈ Set.Icc (0:Vec d) 1,
      ∃ g ∈ S, ∀ x, ‖F (G.leftAction a x) - g x‖ ≤ ε := by
  let T := (Balance.Lines.translates F).curry
  have hc := (isCompact_Icc (a := (0:Vec d)) (b := 1)).image T.continuous
  obtain ⟨s,_,hs,h⟩ := hc.finite_cover_balls he
  refine ⟨hs.toFinset,fun a ha => ?_⟩
  obtain ⟨g,hg,hd⟩ := Set.mem_iUnion₂.mp (h (Set.mem_image_of_mem T ha))
  refine ⟨g,hs.mem_toFinset.mpr hg,fun x => ?_⟩
  rw [← dist_eq_norm_sub]
  change dist (T a x) (g x) ≤ ε
  exact (ContinuousMap.dist_apply_le_dist x).trans (Metric.mem_ball.mp hd).le

lemma morphism_cover (G : Model d) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Regular.Readout G), ∀ (p : ℕ) [NeZero p]
      (u : ZMod p → Vec d), G.Polynomial u → ∀ f : G.Space → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → LipschitzWith L f →
      ∃ b ∈ S, ∃ g : Cycle G p, ∀ x, ‖f (G.project (u x)) - b (G.project (g.rep x))‖ ≤ ε := by
  obtain ⟨T,hT⟩ := lipschitz_cover G L (half_pos he)
  choose S hS using fun F => translated_cover G F (half_pos he)
  refine ⟨T.biUnion S,?_⟩
  intro p _ u hu f hf hl
  obtain ⟨q,hq,h⟩ := hu.lift_zmod
  have hp (x y : ℤ) (hx : (x:ZMod p) = y) : G.EquivMod (q x) (q y) :=
    (h x).trans (by rw [hx]; exact (h y).symm)
  obtain ⟨a,ha,g,hg,_⟩ := normalize hq hp
  obtain ⟨F,hF,h₁⟩ := hT f hf hl
  obtain ⟨b,hb,h₂⟩ := hS F a ha
  refine ⟨b,mem_biUnion.mpr ⟨F,hF,hb⟩,g,fun x => ?_⟩
  have ht : G.leftAction a (G.project (g.rep x)) = G.project (u x) := by
    rw [Model.leftAction_project,Cycle.rep,hg,G.project_eq.mpr (h _),Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [← ht]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F _) _).trans
    ((add_le_add (h₁ _) (h₂ _)).trans_eq (add_halves ε))

#print axioms morphism_cover
end Cyclic.Sharp.Obstruction
end
