import SharpControlKernelLattice

/-!
# Compactness modulo the intersection lattice

Reduce an element x of the kernel to x b in a fixed compact cell of the
source. Its image equals that of the lattice point b, and there are only
finitely many possible images. A fixed lift of each image lets us return
to the kernel without losing compactness.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

lemma group_cell (G : Model d) :
    ∃ C : Set G.Point, IsCompact C ∧ ∀ x : G.Point, ∃ b ∈ G.lattice, x*b ∈ C := by
  refine ⟨G.ofVec '' Metric.closedBall 0 1,(isCompact_closedBall _ _).image
    (show Continuous G.ofVec from continuous_id),fun x => ?_⟩
  obtain ⟨y,he,hb⟩ := G.fundamental (G.ofVec.symm x)
  obtain ⟨b,hb',h⟩ := Model.equiv_iff.mp he
  exact ⟨G.ofVec b,hb',y,by simpa [Metric.mem_closedBall] using hb.norm_le,congrArg G.ofVec h.symm⟩

namespace Filtered
variable (h : Filtered G J φ)

theorem compact_kernel_cell (hc : Continuous φ) (hs : ScaledAxes φ) :
    ∃ C : Set h.realKernel, IsCompact C ∧ ∀ x : h.realKernel,
      ∃ b ∈ G.lattice.comap h.realKernel.subtype, x * b ∈ C := by
  classical
  obtain ⟨A,hA,hcell⟩ := group_cell G
  let R := (h.groupMap '' A) ∩ h.groupMap '' (G.lattice : Set G.Point)
  have hR : R.Finite := h.finite_image_inter hs (hA.image (h.groupMap_continuous hc))
  have lifts (y) (hy : y ∈ R) : ∃ a ∈ G.lattice, h.groupMap a = y := hy.2
  choose! b hb hb' using lifts
  let T := (fun z : G.Point × G.Point => z.1 * z.2⁻¹) '' (A ×ˢ (b '' R))
  have hT : IsCompact T :=
    (hA.prod (hR.image b).isCompact).image (continuous_fst.mul continuous_snd.inv)
  refine ⟨Subtype.val ⁻¹' T,
    (h.realKernel_closed hc).isClosedEmbedding_subtypeVal.isCompact_preimage hT,fun x => ?_⟩
  obtain ⟨a,ha,hxa⟩ := hcell x.val
  have hx : h.groupMap x.val = 1 := x.property
  have he : h.groupMap (x.val*a) = h.groupMap a := by rw [map_mul,hx,one_mul]
  have hr : h.groupMap a ∈ R := ⟨⟨_,hxa,he⟩,⟨a,ha,rfl⟩⟩
  have hk : a * (b (h.groupMap a))⁻¹ ∈ h.realKernel := by
    rw [realKernel,MonoidHom.mem_ker,map_mul,map_inv,hb' _ hr,mul_inv_cancel]
  let z : h.realKernel := ⟨_,hk⟩
  refine ⟨z,G.lattice.mul_mem ha (G.lattice.inv_mem (hb _ hr)),?_⟩
  exact ⟨(x.val*a,b (h.groupMap a)),⟨hxa,⟨_,hr,rfl⟩⟩,mul_assoc _ _ _⟩

theorem kernel_cocompact (hc : Continuous φ) (hs : ScaledAxes φ) :
    CompactSpace (h.realKernel ⧸ G.lattice.comap h.realKernel.subtype) := by
  obtain ⟨C,hC,hR⟩ := h.compact_kernel_cell hc hs
  let L := G.lattice.comap h.realKernel.subtype
  let p : h.realKernel → h.realKernel ⧸ L := QuotientGroup.mk
  have he : p '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨b,hb,hx⟩ := hR x
    exact ⟨x*b,hx,QuotientGroup.mk_mul_of_mem x hb⟩
  have hi : IsCompact (p '' C) := hC.image QuotientGroup.continuous_mk
  rw [he] at hi
  exact ⟨hi⟩

#print axioms compact_kernel_cell
#print axioms kernel_cocompact
end Filtered
end Cyclic.Sharp.Transfer
