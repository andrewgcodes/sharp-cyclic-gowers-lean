import SharpControlRationalKernel

/-!
# The rational factor as a double quotient

The map and the sigma algebra in this statement refer just to the original
group, its lattice, and the real subgroup. Their definitions use no choice
of presentation for the receiving group.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord MeasureTheory
set_option autoImplicit false
variable {d D : ℕ} {G : Model d} {P : Vec d → Prop}

/-- The original lattice projected into the quotient group. -/
def quotientLattice (G : Model d) (K : Subgroup G.Point) [K.Normal] :
    Subgroup (G.Point ⧸ K) := G.lattice.map (QuotientGroup.mk' K)

/-- Projection from the compact nilmanifold to the factor attached to K. -/
def quotientProj (G : Model d) (K : Subgroup G.Point) [K.Normal] :
    G.Space → (G.Point ⧸ K) ⧸ quotientLattice G K :=
  Quotient.lift (fun x : G.Point => QuotientGroup.mk (QuotientGroup.mk (s := K) x))
    (fun a b he => QuotientGroup.eq.mpr (by
      change (QuotientGroup.mk' K a)⁻¹ * QuotientGroup.mk' K b ∈ _
      rw [← map_inv,← map_mul]
      exact Subgroup.mem_map.mpr ⟨_,QuotientGroup.leftRel_apply.mp he,rfl⟩))

lemma quotientProj_project (K : Subgroup G.Point) [K.Normal] (x : Vec d) :
    quotientProj G K (G.project x) =
      QuotientGroup.mk (QuotientGroup.mk (s := K) (G.ofVec x)) := rfl

/-- The Borel factor pulled back from the actual quotient nilmanifold. -/
@[instance_reducible] def quotientSigma (G : Model d) (K : Subgroup G.Point) [K.Normal] : MeasurableSpace G.Space :=
  MeasurableSpace.comap (quotientProj G K) (borel ((G.Point ⧸ K) ⧸ quotientLattice G K))

theorem KernelModel.geometric_factor (h : KernelModel G P D) :
    ∃ (K : Subgroup G.Point) (_ : K.Normal), (∀ x, G.ofVec x ∈ K ↔ P x) ∧
      IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
      CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
      DiscreteTopology (quotientLattice G K) ∧
      CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
      Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
      kernelSigma G P = quotientSigma G K := by
  obtain ⟨_,_,_,_,_,_,hφ,hc,hq,_,hk⟩ := h
  obtain ⟨hcl,hcn,hn,hcomp⟩ := hφ.rational hc hq
  have hs := hφ.scaledAxes hq
  exact ⟨hφ.realKernel,hn,fun x => (hφ.mem_realKernel x).trans (hk x),hcl,hcn,hcomp,
    hφ.projected_discrete hc hs,hφ.projected_cocompact,hφ.projected_continuous,
    hφ.projected_surjective,hφ.projected_sigma hc hs hk⟩

#print axioms KernelModel.geometric_factor
end Cyclic.Sharp.Transfer
