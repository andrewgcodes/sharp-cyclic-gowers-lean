import OrdersDescentQualitativeNet
import OrdersNetworkCountsReadout
import OrdersCoordFinite
import OrdersCoordRealize

/-! Compact families of arbitrary translates can be absorbed into a
finite list of continuous readouts. Centering is carried out only after
lifting a polynomial morphism to an integer curve. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Metric Finset
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {d : ℕ}

lemma lipschitz_cover (G : Model d) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset G.Readout, ∀ f : G.Space → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → LipschitzWith L f →
      ∃ g ∈ S, ∀ x, ‖f x - g x‖ ≤ ε := by
  have hL : (1:ℝ) ≤ (L:ℝ) + 1 := le_add_of_nonneg_left L.coe_nonneg
  obtain ⟨S,_,h⟩ := bounded_net (X := G.Space) hL he
  refine ⟨S,fun f hf hl => h ⟨f,hl.continuous⟩ hf ?_⟩
  exact hl.weaken (show (L:ℝ) ≤ (L:ℝ) + 1 from le_add_of_nonneg_right zero_le_one)

lemma translated_cover (G : Model d) (F : G.Readout) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset G.Readout, ∀ a ∈ Set.Icc (0:Vec d) 1,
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

theorem morphism_cover (G : Model d) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset G.Readout, ∀ (p : ℕ) [NeZero p]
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

theorem uniform_models {D k M : ℕ} (R : ∀ (d : ℕ), Model d → ℕ → Prop)
    (h : ∀ (d : ℕ), d < D → ∀ G : Model d,
      ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → P ≤ p → R d G p) :
    ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → P ≤ p → ∀ d, d < D → ∀ G : Model d,
      G.step = k → G.PresentationHeight M → R d G p := by
  choose P hP using fun i : Fin D => h i.val i.isLt
  let S := fun i : Fin D => (finite_models i.val k M).toFinset
  let N := fun i : Fin D => (S i).sup (P i)
  refine ⟨univ.sup N,?_⟩
  intro p hp ht d hd G hs hG
  let i : Fin D := ⟨d,hd⟩
  have hg : G ∈ S i := (finite_models d k M).mem_toFinset.mpr ⟨hs,hG⟩
  exact hP i G _ hp ((le_sup (f := P i) hg).trans
    ((le_sup (f := N) (mem_univ i)).trans ht))

#print axioms morphism_cover
#print axioms uniform_models
end Cyclic.Orders.Nil.Lower
end
