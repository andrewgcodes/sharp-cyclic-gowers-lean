import SharpShortBalanceMean
import SharpCoordCycle
import SharpNetworkSplitTopology

/-! Degree one in the original model coordinates. The orbit is a
linear progression, and the torus-to-model projection is continuous
despite the use of a discontinuous representative in its definition. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}

namespace First
variable (G : Model d) (h : degree G 1)

lemma weight (i : Fin d) (h : degree G 1) : G.w i = 1 :=
  le_antisymm (h i) (G.positive i)

def label (h : degree G 1) (l : Z d) (hl : l ≠ 0) : Test G where
  k := 1
  pos := le_rfl
  le := by decide
  l := l
  ne := hl
  support i hi := (hi (weight G i h)).elim
  kills i j hij := by rw [weight G i h,weight G j h] at hij; omega

def project (x : Torus d) := G.project (Ext.rep x)

lemma preserving : MeasurePreserving (project G) (haar d) G.haar :=
  G.project_preserving.comp (Ext.measurePreserving_rep d)

lemma integral_project (F : Regular.Readout G) :
    (∫ x, F (project G x) ∂haar d) = ∫ x, F x ∂G.haar := by
  have hp := preserving G
  rw [← hp.map_eq]
  exact (integral_map hp.aemeasurable F.continuous.aestronglyMeasurable).symm

include h

lemma mul_eq (x y : Vec d) : G.mul x y = x+y :=
  funext fun i => G.mul_low (G.level_one x) (G.level_one y) i (by have := h i; omega)

lemma project_torus (x : Vec d) : project G (Ext.torus x) = G.project x := by
  have hi : Coord.integral (Split.cast (Ext.floorTuple x)) := fun i => ⟨Ext.floorTuple x i,rfl⟩
  have he := G.equiv_mul hi (Ext.rep (Ext.torus x))
  rw [mul_eq G h,Split.split_rep] at he
  exact G.project_eq.mpr he

lemma continuous_project : Continuous (project G) := by
  rw [((Split.torus_open d).isQuotientMap (Split.torus_cont d) (Split.torus_onto d)).continuous_iff,
    show project G ∘ Ext.torus = G.project from funext (project_torus G h)]
  exact G.project_continuous

lemma path (g : Cycle G p) (n : ℤ) : g.path n = (n:ℝ) • lead 1 g.path := by
  have he (x : Vec d) : lift G 1 (part G 1 x) = x := by
    funext i
    rw [lift_part,if_pos (weight G i h)]
  have ht := congrArg (lift G 1) (g.first n)
  rw [he,map_smul,Cycle.a,he] at ht
  exact ht

lemma mean [NeZero p] (g : Cycle G p) (F : Regular.Readout G) :
    g.mean F = 𝔼 x : ZMod p, F (project G (Escape.orbit (lead 1 g.path) x)) := by
  apply expect_congr rfl
  intro x _
  rw [Cycle.rep,path G h,Int.cast_natCast,Escape.orbit,project_torus G h]

theorem distributed_all (F : Regular.Readout G) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset (Test G), ∀ (p : ℕ) [NeZero p] (g : Cycle G p),
      Avoid T g.path → ‖g.mean F - ∫ y, F y ∂G.haar‖ ≤ ε := by
  obtain ⟨S,hS,H⟩ := Escape.orbit_distribution (fun x => F (project G x))
    (F.continuous.comp (continuous_project G h)) ε hε
  let L := fun l : S => label G h l.val (hS l.val l.property)
  refine ⟨univ.image L,?_⟩
  intro p _ g hav
  have hp := g.integral_period
  rw [path G h,Int.cast_natCast] at hp
  rw [mean G h,← integral_project]
  exact H p _ hp (fun k hk => hav (L ⟨k,hk⟩) (mem_image_of_mem _ (mem_univ _)))

end First

theorem degree_one (G : Model d) (h : degree G 1) : Distributed G := by
  intro F ε hε
  obtain ⟨T,hT⟩ := First.distributed_all G h F ε hε
  exact ⟨T,0,fun p _ _ _ g => hT p g⟩

#print axioms First.distributed_all
#print axioms degree_one
end Cyclic.Sharp.Balance
end
