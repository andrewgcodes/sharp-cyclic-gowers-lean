import SharpControlKernelCompact

/-! Identification of the previously constructed factor with the
quotient by the real kernel and the image of the original lattice. -/
noncomputable section
namespace Cyclic.Sharp.Transfer.Filtered
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  (h : Filtered G J φ)

attribute [local instance] realKernel_normal

lemma mem_subgroup {x : G.Point} :
    x ∈ h.subgroup ↔ ∃ b ∈ G.lattice, h.groupMap x = h.groupMap b := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨G.ofVec b,hb,congrArg J.ofVec he⟩
  rintro ⟨b,hb,he⟩
  exact ⟨G.ofVec.symm b,hb,congrArg J.ofVec.symm he⟩

theorem subgroup_eq : h.subgroup = h.realKernel ⊔ G.lattice := by
  apply le_antisymm
  · intro x hx
    obtain ⟨b,hb,hxb⟩ := h.mem_subgroup.mp hx
    have hk : x*b⁻¹ ∈ h.realKernel := by
      rw [realKernel,MonoidHom.mem_ker,map_mul,map_inv,hxb,mul_inv_cancel]
    have he : x*b⁻¹*b ∈ h.realKernel ⊔ G.lattice :=
      (h.realKernel ⊔ G.lattice).mul_mem (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hb)
    simpa using he
  apply sup_le _ h.contains_lattice
  exact fun x hx => h.mem_subgroup.mpr ⟨1,G.lattice.one_mem,
    (MonoidHom.mem_ker.mp hx).trans (map_one _).symm⟩

def projectedLattice : Subgroup (G.Point ⧸ h.realKernel) :=
  G.lattice.map (QuotientGroup.mk' h.realKernel)

lemma projected_mem (x : G.Point) :
    QuotientGroup.mk (s := h.realKernel) x ∈ h.projectedLattice ↔ x ∈ h.subgroup := by
  rw [h.mem_subgroup,projectedLattice,Subgroup.mem_map]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq,realKernel,MonoidHom.mem_ker,
    map_mul,map_inv,inv_mul_eq_one,eq_comm]

def onQuotient : G.Point ⧸ h.realKernel →* J.Point :=
  QuotientGroup.lift h.realKernel h.groupMap le_rfl

lemma onQuotient_continuous (hc : Continuous φ) : Continuous h.onQuotient :=
  (QuotientGroup.isQuotientMap_mk h.realKernel).continuous_iff.mpr (h.groupMap_continuous hc)

theorem projected_discrete (hc : Continuous φ) (hs : ScaledAxes φ) :
    DiscreteTopology h.projectedLattice := by
  let C := J.ofVec '' Metric.closedBall (0 : Vec e) 1
  let U := J.ofVec.symm ⁻¹' Metric.ball (0 : Vec e) 1
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image (show Continuous J.ofVec from continuous_id)
  have hU : IsOpen U :=
    Metric.isOpen_ball.preimage (show Continuous J.ofVec.symm from continuous_id)
  have hsub : U ⊆ C := fun x hx => ⟨J.ofVec.symm x,Metric.ball_subset_closedBall hx,rfl⟩
  let A := C ∩ h.groupMap '' (G.lattice : Set G.Point)
  have hA : A.Finite := h.finite_image_inter hs hC
  have hopen : IsOpen (U \ (A \ {1})) := hU.sdiff hA.sdiff.isClosed
  apply discreteTopology_of_isOpen_singleton_one
  refine isOpen_induced_iff.mpr ⟨_,hopen.preimage (h.onQuotient_continuous hc),?_⟩
  ext z
  change h.onQuotient z.val ∈ U \ (A \ {1}) ↔ z = 1
  constructor
  · rintro ⟨hu,hn⟩
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp z.property
    have hm : h.onQuotient z.val = h.groupMap x := by rw [← he];rfl
    have ha : h.onQuotient z.val ∈ A := ⟨hsub hu,⟨x,hx,hm.symm⟩⟩
    have h1 : h.onQuotient z.val = 1 := by
      by_contra h'
      exact hn ⟨ha,h'⟩
    apply Subtype.ext
    rw [← he,QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff x).mpr (MonoidHom.mem_ker.mpr (hm.symm.trans h1))
  rintro rfl
  change h.onQuotient 1 ∈ _
  rw [map_one]
  exact ⟨show (0 : Vec e) ∈ Metric.ball 0 1 from Metric.mem_ball_self zero_lt_one,
    fun he => he.2 rfl⟩

def projectedFactor : G.Space → (G.Point ⧸ h.realKernel) ⧸ h.projectedLattice :=
  Quotient.lift (fun x : G.Point => QuotientGroup.mk (QuotientGroup.mk (s := h.realKernel) x))
    (fun a b he => QuotientGroup.eq.mpr (by
      change (QuotientGroup.mk' h.realKernel a)⁻¹ * QuotientGroup.mk' h.realKernel b ∈ _
      rw [← map_inv,← map_mul,QuotientGroup.mk'_apply,h.projected_mem]
      exact h.contains_lattice (QuotientGroup.leftRel_apply.mp he)))

lemma projected_continuous : Continuous h.projectedFactor :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk (N := h.realKernel)))

lemma projected_surjective : Function.Surjective h.projectedFactor := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨G.project (G.ofVec.symm g),rfl⟩

theorem projected_cocompact :
    CompactSpace ((G.Point ⧸ h.realKernel) ⧸ h.projectedLattice) := by
  have hc := isCompact_range h.projected_continuous
  rw [h.projected_surjective.range_eq] at hc
  exact ⟨hc⟩

theorem projected_eq (x y : G.Space) :
    h.projectedFactor x = h.projectedFactor y ↔ h.factor x = h.factor y := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  obtain ⟨b,rfl⟩ := G.project_surjective y
  change QuotientGroup.mk (s := h.projectedLattice) (QuotientGroup.mk' h.realKernel (G.ofVec a)) =
    QuotientGroup.mk (QuotientGroup.mk' h.realKernel (G.ofVec b)) ↔
    QuotientGroup.mk (s := h.subgroup) (G.ofVec a) = QuotientGroup.mk (G.ofVec b)
  rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul,QuotientGroup.mk'_apply,h.projected_mem]

#print axioms subgroup_eq
#print axioms projected_discrete
#print axioms projected_cocompact
#print axioms projected_eq
end Cyclic.Sharp.Transfer.Filtered
