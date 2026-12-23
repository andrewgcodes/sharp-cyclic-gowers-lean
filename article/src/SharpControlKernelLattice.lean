import SharpControlQuotient

/-!
# The lattice image under a filtered homomorphism

An integral multiple of each axis mapping to the target lattice
ensures that the image of the entire source lattice lies in finitely
many right lattice cosets. It therefore meets each compact set in
only finitely many points, even when the real map has a kernel.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

lemma lattice_finite (G : Model d) {S : Set G.Point} (hs : IsCompact S) :
    (S ∩ (G.lattice : Set G.Point)).Finite :=
  (hs.inter_right G.lattice_closed).finite
    ((isDiscrete_iff_discreteTopology.mpr G.lattice_discrete).mono Set.inter_subset_right)

namespace Filtered
variable (h : Filtered G J φ)

/-- The homomorphism on the simply connected groups. -/
def groupMap (h : Filtered G J φ) : G.Point →* J.Point where
  toFun g := J.ofVec (φ (G.ofVec.symm g))
  map_one' := congrArg J.ofVec h.zero
  map_mul' x y := congrArg J.ofVec (h.mul (G.ofVec.symm x) (G.ofVec.symm y))

lemma groupMap_ofVec (g : Vec d) : h.groupMap (G.ofVec g) = J.ofVec (φ g) := rfl

lemma groupMap_continuous (hc : Continuous φ) : Continuous h.groupMap := hc

def realKernel (h : Filtered G J φ) : Subgroup G.Point := h.groupMap.ker

lemma mem_realKernel (x : Vec d) : G.ofVec x ∈ h.realKernel ↔ φ x = 0 := Iff.rfl

lemma realKernel_normal : h.realKernel.Normal := h.groupMap.normal_ker

lemma realKernel_closed (hc : Continuous φ) : IsClosed (h.realKernel : Set G.Point) :=
  isClosed_eq (h.groupMap_continuous hc) continuous_const

lemma finite_representatives (hs : ScaledAxes φ) :
    ∃ A : Set G.Point, A.Finite ∧ ∀ b ∈ G.lattice, ∃ a ∈ A, ∃ z ∈ J.lattice,
      h.groupMap b = h.groupMap a * z := by
  obtain ⟨R,_,he⟩ := h.integer_cell hs
  let B := G.ofVec '' Metric.closedBall 0 R
  have hB : IsCompact B :=
    (isCompact_closedBall _ _).image (show Continuous G.ofVec from continuous_id)
  refine ⟨B ∩ (G.lattice : Set G.Point),lattice_finite _ hB,fun b hb => ?_⟩
  obtain ⟨y,hy,hn,hby⟩ := he (G.ofVec.symm b) hb
  obtain ⟨z,hz,heq⟩ := Model.equiv_iff.mp hby.symm
  exact ⟨G.ofVec y,⟨⟨y,by simpa [Metric.mem_closedBall] using hn,rfl⟩,hy⟩,
    J.ofVec z,hz,congrArg J.ofVec heq.symm⟩

lemma finite_image_inter (hs : ScaledAxes φ) {S : Set J.Point} (hc : IsCompact S) :
    (S ∩ (h.groupMap '' (G.lattice : Set G.Point))).Finite := by
  obtain ⟨A,hA,hcoset⟩ := h.finite_representatives hs
  let B := (fun p : J.Point × J.Point => p.1⁻¹ * p.2) '' ((h.groupMap '' A) ×ˢ S)
  have hB : IsCompact B :=
    ((hA.image h.groupMap).isCompact.prod hc).image (continuous_fst.inv.mul continuous_snd)
  have hfin := (hA.prod (lattice_finite J hB)).image
    (fun p : G.Point × J.Point => h.groupMap p.1 * p.2)
  apply hfin.subset
  rintro _ ⟨hx,b,hb,rfl⟩
  obtain ⟨a,ha,z,hz,he⟩ := hcoset b hb
  have hm : z ∈ B :=
    ⟨(h.groupMap a,h.groupMap b),⟨⟨a,ha,rfl⟩,hx⟩,by dsimp only;rw [he,inv_mul_cancel_left]⟩
  exact ⟨(a,z),⟨ha,hm,hz⟩,he.symm⟩

#print axioms realKernel_normal
#print axioms realKernel_closed
#print axioms finite_image_inter
end Filtered
end Cyclic.Sharp.Transfer
