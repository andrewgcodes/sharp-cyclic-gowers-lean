import OrdersPartnersAverageHull
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
namespace Cyclic.Orders.Nil
open Finset MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option autoImplicit false

variable {Y L : Type} [TopologicalSpace Y] [MeasurableSpace Y] [Group L] [TopologicalSpace L]
variable {μ : Measure Y} {ρ : Measure (Y × Y)} {R : L → Y → Y}

namespace FaceLaw

variable [BorelSpace Y] (h : FaceLaw μ ρ R)
include h

lemma preserving (l : L) : MeasurePreserving (R l) μ μ := by
  have hm : Measurable (R l) :=
    (h.cont.comp (continuous_const (y := l) |>.prodMk continuous_id)).measurable
  refine ⟨hm,?_⟩
  rw [← h.fst.map_eq,Measure.map_map hm h.fst.measurable]
  exact (h.fst.comp (h.left l)).map_eq.trans h.fst.map_eq.symm

/-- An almost everywhere invariant measurable function has equal values
at the two ends of the joining. Fubini first picks a common conull set
of base points. The group element connecting the pair may then depend
on the pair, since right translation preserves the Haar null sets. -/
theorem invariant_pair [SecondCountableTopology Y] [SFinite μ] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
    {v : Y → ℂ} (hv : Measurable v) (hi : ∀ l, ∀ᵐ y ∂μ, v (R l y) = v y) :
    ∀ᵐ p ∂ρ, v p.1 = v p.2 := by
  let _ := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let σ := (Measure.haar : Measure L)
  have hc : ∀ᵐ y ∂μ, ∀ᵐ l ∂σ, v (R l y) = v y := by
    refine (Measure.ae_ae_comm (p := fun l y => v (R l y) = v y) ?_).mp (ae_of_all _ hi)
    exact measurableSet_eq_fun (hv.comp h.cont.measurable) (hv.comp measurable_snd)
  filter_upwards [h.orbit,h.fst.quasiMeasurePreserving.ae hc,
    h.snd.quasiMeasurePreserving.ae hc] with p hp hx hy
  obtain ⟨k,hk⟩ := hp
  have ht := (quasiMeasurePreserving_mul_right σ k).ae hx
  obtain ⟨l,hl,h'l⟩ := (ht.and hy).exists
  change v (R (l*k) p.1) = v p.1 at hl
  rw [h.mul,hk] at hl
  exact hl.symm.trans h'l

end FaceLaw

namespace Averaging

abbrev Space {X : Type} [MeasurableSpace X] (ν : Measure X) := Lp ℂ 2 ν

section Pull
variable {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
variable {η : Measure X} {σ : Measure A} {τ : Measure B}
variable {f : X → A} {g : A → B}

def pull (hf : MeasurePreserving f η σ) : Space σ →ₗᵢ[ℂ] Space η :=
  Lp.compMeasurePreservingₗᵢ ℂ f hf

lemma pull_ae (hf : MeasurePreserving f η σ) (v : Space σ) :
    (fun x => pull hf v x) =ᵐ[η] (fun x => v (f x)) :=
  Lp.coeFn_compMeasurePreserving v hf

lemma pull_comp (hf : MeasurePreserving f η σ) (hg : MeasurePreserving g σ τ)
    (v : Space τ) : pull hf (pull hg v) = pull (hg.comp hf) v :=
  (Lp.compMeasurePreserving_comp_apply v hg hf).symm

lemma pull_congr {f' : X → A} (hf : MeasurePreserving f η σ)
    (hf' : MeasurePreserving f' η σ) (he : ∀ x, f x = f' x) (v : Space σ) :
    pull hf v = pull hf' v := by
  obtain rfl := funext he
  rfl

lemma pull_inner (hf : MeasurePreserving f η σ) (u v : Space σ) :
    ⟪pull hf u,pull hf v⟫_ℂ = ⟪u,v⟫_ℂ := (pull hf).inner_map_map _ _

end Pull
end Averaging

namespace FaceLaw
open Averaging

variable [BorelSpace Y] (h : FaceLaw μ ρ R)

def translate (h : FaceLaw μ ρ R) (l : L) : Space μ →ₗᵢ[ℝ] Space μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (R l) (h.preserving l)

include h

lemma translate_comp (l k : L) (v : Space μ) :
    h.translate l (h.translate k v) = h.translate (k*l) v := by
  change pull (h.preserving l) (pull (h.preserving k) v) = pull (h.preserving (k*l)) v
  rw [pull_comp]
  exact pull_congr _ _ (fun y => (h.mul k l y).symm) v

lemma pull_fixed [SecondCountableTopology Y] [SFinite μ] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
    {u : Space μ} (hu : ∀ l, h.translate l u = u) :
    pull h.fst u = pull h.snd u := by
  have hi (l : L) : ∀ᵐ y ∂μ, u (R l y) = u y := by
    have he : pull (h.preserving l) u = u := hu l
    have ha := pull_ae (h.preserving l) u
    rw [he] at ha
    exact ha.symm
  have hp : (fun p => u p.1) =ᵐ[ρ] (fun p => u p.2) :=
    h.invariant_pair (Lp.stronglyMeasurable u).measurable hi
  exact Lp.ext ((pull_ae h.fst u).trans (hp.trans (pull_ae h.snd u).symm))

#print axioms invariant_pair
#print axioms pull_fixed
end FaceLaw

end Cyclic.Orders.Nil
end
