import OrdersNetworkPairMixed
import OrdersNetworkPairLog

/-! Paired model interface. The two marginal laws are Haar and have
the same uniform horizontal coordinate. Independent vertical translations
of the two entries preserve their joint law. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

lemma base_preserving : MeasurePreserving (base G) G.haar (law G) := by
  have hm := (base_continuous G).measurable
  let μ := G.haar.map (base G)
  let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  let _ : μ.IsAddLeftInvariant := by
    constructor
    intro t
    have hp := G.haar_invariant (shift G t)
    have ht : Measurable (fun u => t + u) := measurable_const.add measurable_id
    have he : (fun u => t + u) ∘ base G = base G ∘ G.leftAction (shift G t) := by
      funext x
      simp only [Function.comp_apply,base_action,base_shift]
    rw [show μ = _ from rfl,Measure.map_map ht hm,he,← Measure.map_map hm hp.measurable,hp.map_eq]
  exact ⟨hm,Sharp.Split.unique_prob μ (law G)⟩

lemma same_base (z : (H G).Space) : base G (fst G z) = base G (snd G z) := by
  have h : joint G z ∈ Set.range (joint G) := Set.mem_range_self z
  rw [joint_range] at h
  exact h

theorem vertical_moves {x y : Vec d} (hx : G.level 2 x) (hy : G.level 2 y) :
    MeasurePreserving (Prod.map (G.leftAction x) (G.leftAction y))
      ((H G).haar.map (joint G)) ((H G).haar.map (joint G)) := by
  have ha : G.Agree 2 x y := fun i h => (hx i h).trans (hy i h).symm
  have he : Prod.map (G.leftAction x) (G.leftAction y) ∘ joint G =
      joint G ∘ (H G).leftAction (pack G x y) := by
    funext z
    simp only [Function.comp_apply,joint,Prod.map_apply,fst_action,snd_action,pack_left,
      pack_right G ha]
  have hm := (G.haar_invariant x).prod (G.haar_invariant y)
  have ht := (H G).haar_invariant (pack G x y)
  have hj := (joint_embedding G).measurable
  refine ⟨hm.measurable,?_⟩
  rw [Measure.map_map hm.measurable hj,he,← Measure.map_map hj ht.measurable,ht.map_eq]

#print axioms base_preserving
#print axioms vertical_moves
#print axioms split_cubes
#print axioms marked
end Cyclic.Orders.Nil.Pair
end
