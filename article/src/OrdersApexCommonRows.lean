import OrdersApexCommonDefs
import OrdersApexCarrySum
import OrdersMomentsHierarchy

/-! Compress every lower vertex sum with one dictionary on the
base, then pull the result back along the reduction. Weight zero is
handled explicitly because only the zero argument is allowed there. -/
noncomputable section
namespace Cyclic.Orders.Agreement.CoverCarry
open Finset Propagate
open scoped Classical BigOperators
set_option autoImplicit false
variable {H K : Type} [AddCommGroup H] [AddCommGroup K] {k e L r : ℕ}
  {D : Finset (H → ℝ)} {z : ℝ}

def pull (ρ : K →+ H) (D : Finset (H → ℝ)) := D.image fun f => f ∘ ρ

lemma pull_dict (ρ : K →+ H) (hd : Dict e L D) : Dict e L (pull ρ D) := by
  refine ⟨card_image_le.trans hd.1,?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  exact (hd.2 g hg).comp ρ

lemma points_lift (ρ : K →+ H) (x : Params k K) :
    ∀ y ∈ points (mapCube ρ x), ∃ t ∈ points x, ρ t = y := by
  intro y hy
  simp only [points,inputs,args,image_singleton,empty_union,mem_union,mem_singleton,
    mem_biUnion,mem_univ,true_and,mapCube,AddMonoidHom.id_apply,Function.comp_apply] at hy
  rcases hy with rfl|⟨i,rfl⟩
  · exact ⟨x.2,Reduce.mem_points_base x,rfl⟩
  exact ⟨x.1 i,Reduce.mem_points_step x i,rfl⟩

lemma pull_n (ρ : K →+ H) (x : Params k K) (hz : N e L D (points (mapCube ρ x)) z) :
    N e L (pull ρ D) (points x) z := by
  apply Span.enlarge hz
  intro a ha
  obtain ⟨f,hf,y,hy,rfl⟩ := mem_generators.mp ha
  obtain ⟨t,ht,rfl⟩ := hy.lift (points_lift ρ x)
  exact mem_generators.mpr ⟨f ∘ ρ,mem_image_of_mem _ hf,t,ht,rfl⟩

def vertices (c : Params k H) : Finset H := univ.image fun t => slot t c

lemma vertex_generators {M : ℕ} (hd : Dict e M D) (c : Params k H) :
    evals D c ⊆ generators e D (vertices c) := by
  intro y hy
  obtain ⟨⟨f,w⟩,hf,rfl⟩ := mem_image.mp hy
  have hm : f ∈ D := (mem_product.mp hf).1
  by_cases he : 1 ≤ e
  · exact mem_generators.mpr ⟨f,hm,slot w c,
      (Span.atom (mem_image_of_mem _ (mem_univ w))).mono he,rfl⟩
  obtain rfl : e = 0 := by omega
  exact mem_generators.mpr ⟨f,hm,0,Span.nil,((hd.2 f hm).zero_const _).symm⟩

lemma joint {F : Fin r → H → ℝ} (hr : r ≤ L) (hF : ∀ i, NP e L (F i))
    (hD : Dict e L D) : Dict e (k+(L+L)) (D ∪ univ.image F) := by
  refine ⟨(card_union_le _ _).trans ?_,?_⟩
  · have hi : (univ.image F).card ≤ L :=
      card_image_le.trans (by simpa using hr)
    exact (Nat.add_le_add hD.1 hi).trans (Nat.le_add_left _ _)
  intro f hf
  apply NP.mono (L := L) _ (by omega)
  rcases mem_union.mp hf with hh|hh
  · exact hD.2 f hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hh
  exact hF i

theorem absorb (e k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L r : ℕ}, 2 ≤ L → r ≤ L →
      ∀ {F : Fin r → H → ℝ}, (∀ i, NP e L (F i)) → ∀ {D : Finset (H → ℝ)}, Dict e L D →
      ∃ J, Dict e (L^C) J ∧ ∀ (c : Params k H) {u v : ℝ},
        N e L D (points c) u → Carry.Rows L F c v → N e (L^C) J (points c) (u+v) := by
  obtain ⟨a,ha,hc⟩ := compression e
  obtain ⟨C,hC,hsize⟩ :=
    ((((Rate.const k).add (Rate.self.add Rate.self)).pow a).add (Rate.const 1))
  refine ⟨C,hC,?_⟩
  intro H _ L r hL hr F hF D hD
  let M := k+(L+L)
  have hM : L ≤ M := by unfold M;omega
  have hn : M^a + 1 ≤ L^C := hsize L hL
  let E := D ∪ univ.image F
  have he : Dict e M E := joint hr hF hD
  obtain ⟨J,hsub,hJ,hcomp⟩ := hc M (hL.trans hM) he
  refine ⟨J,hJ.mono (by omega),?_⟩
  intro c u v hu hv
  obtain ⟨z,hz,rfl⟩ := hv
  have hmat := of_matrix (D := E) (A := F) hr (fun i => mem_union_right _
    (mem_image_of_mem _ (mem_univ i))) c z hz
  have hspan : ∀ y ∈ vertices c, Span (points c) (2^M) y := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact (Reduce.span_slot c t).mono ((show 1+k ≤ M by unfold M;omega).trans (le_two _))
  have hu' : N e (M^a) J (points c) u := hu.weaken le_rfl (hM.trans (le_pow ha))
    (Subset.trans subset_union_left hsub) (Subset.refl _)
  exact (hu'.add (hcomp hspan (hmat.enlarge (vertex_generators he c)))).mono hn

#print axioms pull_n
#print axioms absorb
end Cyclic.Orders.Agreement.CoverCarry
end
