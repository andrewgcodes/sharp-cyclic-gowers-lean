import OrdersDescentTorusAction
import OrdersDescentSelect

/-! Every constant shift along an edge is a cube of elements of the top
layer. The edge average therefore agrees with the original Haar cube mean. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z eps haar)
open scoped Classical BigOperators
set_option autoImplicit false
variable {a d t : ℕ}

namespace Central
variable {G : Model d} (A : Central G t)

def Admissible (z : Vertex a → Torus t) : Prop :=
  ∃ c, G.Cube c ∧ ∀ w y, A.act (z w) y = G.leftAction (c w) y

lemma add_admissible {z z' : Vertex a → Torus t}
    (h : A.Admissible z) (h' : A.Admissible z') : A.Admissible (fun w => z w + z' w) := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨c',hc',he'⟩ := h'
  exact ⟨_,hc.mul hc',fun w y => by rw [A.add, he, he', G.action_mul]⟩

lemma sum_admissible {ι : Type} [Fintype ι] (z : ι → Vertex a → Torus t)
    (h : ∀ j, A.Admissible (z j)) : A.Admissible (fun w => ∑ j, z j w) := by
  suffices ∀ S : Finset ι, A.Admissible (fun w => ∑ j ∈ S, z j w) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_, Model.Cube.const G 0, fun _ _ => by simp [A.zero]⟩
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact A.add_admissible (h j) ih

def RealizedAt (a : ℕ) : Prop :=
  ∀ z, ∃ x, G.level a x ∧ ∀ y, A.act z y = G.leftAction x y

lemma one_edge (ha : A.RealizedAt (a-1)) (i : Fin a) (v : Vertex a) (z : Torus t) :
    A.Admissible (fun w => if w.erase i = v then z else 0) := by
  by_cases hi : i ∈ v
  · have hn (w : Vertex a) : w.erase i ≠ v := by
      intro h; exact notMem_erase i w (h.symm ▸ hi)
    exact ⟨_,Model.Cube.const G 0,fun w _ => by simp [hn w, A.zero]⟩
  obtain ⟨x,hx,he⟩ := ha z
  have hu : Disjoint v (insert i v)ᶜ :=
    subset_compl_iff_disjoint_right.mp (by simp)
  have hcard : v.card + (insert i v)ᶜ.card ≤ a-1 := by
    have hle := card_le_univ (insert i v)
    simp only [card_compl,card_insert_of_notMem hi,Fintype.card_fin] at hle ⊢
    omega
  refine ⟨_,Model.Cube.basic v (insert i v)ᶜ hu (G.level_mono hcard hx),fun w y => ?_⟩
  have hiff : (v ⊆ w ∧ Disjoint (insert i v)ᶜ w) ↔ w.erase i = v := by
    rw [disjoint_comm, ← subset_compl_iff_disjoint_right,compl_compl]
    constructor
    · rintro ⟨h₀,h₁⟩
      exact Subset.antisymm (fun j hj => (mem_insert.mp (h₁ (mem_erase.mp hj).2)).resolve_left
        (mem_erase.mp hj).1) fun j hj => mem_erase.mpr ⟨fun h => hi (h ▸ hj), h₀ hj⟩
    · intro h
      rw [← h]
      exact ⟨erase_subset _ _, fun j hj => by
        by_cases hji : j = i
        · exact mem_insert.mpr (Or.inl hji)
        · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hji,hj⟩))⟩
  simp only [Model.face,hiff]
  split
  · exact he y
  · rw [A.zero,G.action_zero]

lemma mask_admissible (ha : A.RealizedAt (a-1)) (z : EdgeNoise a t) :
    A.Admissible (mask z) := by
  refine A.sum_admissible (fun i w => z i (w.erase i)) (fun i => ?_)
  have h := A.sum_admissible
    (fun v w => if w.erase i = v then z i v else 0)
    (fun v => A.one_edge ha i v (z i v))
  simpa only [sum_ite_eq, mem_univ, if_true] using h

theorem edgeMean_eq (ha : A.RealizedAt (a-1)) (F : G.Readout) :
    A.edgeMean a F = G.meanCube a F := by
  have he (z : EdgeNoise a t) :
      G.mixed a (fun w x => F (A.act (mask z w) x)) = G.meanCube a F := by
    obtain ⟨c,hc,hc'⟩ := A.mask_admissible ha z
    have hp := G.haarCubes_invariant a hc
    let P := G.productAt (a := a) (fun _ => F)
    have hP : Continuous P :=
      Noise.weight_cont (f := fun q : Vertex a → G.Space => fun w => F (q w))
        fun w => F.continuous.comp (continuous_apply w)
    unfold Model.mixed
    simp only [hc']
    have hI := (integral_map (μ := G.haarCubes a) hp.measurable.aemeasurable hP.aestronglyMeasurable).symm
    rw [hp.map_eq] at hI
    exact hI
  simp only [edgeMean,he,integral_const,probReal_univ,one_smul]

theorem mode_sum (a : ℕ) (ha : 1 ≤ a) (h : A.RealizedAt (a-1))
    (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) :
    HasSum (fun χ => G.meanCube a (A.mode F χ)) (G.meanCube a F) := by
  rw [← A.edgeMean_eq h F (a := a)]
  exact A.edge_sum a F hF ha

end Central

namespace Model
variable (G : Model d)

theorem top_realized : G.topAction.RealizedAt G.step :=
  fun z => ⟨_, G.level_topPart (Sharp.Ext.rep z), fun _ => rfl⟩

theorem top_sum (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) :
    HasSum (fun χ => G.meanCube (G.step+1) (G.topAction.mode F χ))
      (G.meanCube (G.step+1) F) :=
  G.topAction.mode_sum (G.step+1) (by omega) G.top_realized F hF

theorem top_select_sq (hk : 1 ≤ G.step) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (h : η ≤ ‖G.meanCube (G.step+1) F‖) :
    ∃ χ, η^2 ≤ ‖G.meanCube (G.step+1) (G.topAction.mode F χ)‖ := by
  apply G.topAction.edge_select_sq (by omega) F hF hη
  rw [G.topAction.edgeMean_eq (a := G.step+1) G.top_realized]
  exact h

theorem top_selection (hk : 1 ≤ G.step) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (h : eps n ≤ ‖G.meanCube (G.step+1) F‖) :
    ∃ χ, eps (3*n) ≤ ‖G.meanCube (G.step+1) (G.topAction.mode F χ)‖ := by
  apply G.topAction.edge_selection (by omega) F hF hn
  rw [G.topAction.edgeMean_eq (a := G.step+1) G.top_realized]
  exact h

#print axioms Central.edgeMean_eq
#print axioms top_sum
#print axioms top_select_sq
#print axioms top_selection
end Model
end Cyclic.Orders.Nil
end
