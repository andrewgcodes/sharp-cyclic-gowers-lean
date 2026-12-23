import OrdersDenomFactor
import OrdersCoordIdeal
import OrdersNetworkHaar

/-! The intersection lattice of a real kernel is cocompact. Reducing a
point of the kernel to a compact cell gives one of finitely many lattice
images in the target. One correcting lattice lift per image suffices. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

namespace Model

lemma group_cell (G : Model d) :
    ∃ C : Set G.Point, IsCompact C ∧ ∀ x : G.Point, ∃ b ∈ G.lattice, x*b ∈ C := by
  refine ⟨G.ofVec '' Metric.closedBall 0 1,(isCompact_closedBall _ _).image
    (show Continuous G.ofVec from continuous_id),fun x => ?_⟩
  obtain ⟨y,he,hb⟩ := G.fundamental (G.ofVec.symm x)
  obtain ⟨b,hb',h⟩ := Model.equiv_iff.mp he
  exact ⟨G.ofVec b,hb',y,by simpa [Metric.mem_closedBall] using hb.norm_le,congrArg G.ofVec h.symm⟩

lemma finite_lattice (G : Model d) {S : Set G.Point} (hs : IsCompact S) :
    (S ∩ (G.lattice : Set G.Point)).Finite :=
  (hs.inter_right G.lattice_closed).finite
    ((isDiscrete_iff_discreteTopology.mpr G.lattice_discrete).mono Set.inter_subset_right)

namespace Hom
variable (π : G.Hom J)

def groupMap : G.Point →* J.Point where
  toFun g := J.ofVec (π.toFun (G.ofVec.symm g))
  map_one' := congrArg J.ofVec π.zero
  map_mul' x y := congrArg J.ofVec (π.mul (G.ofVec.symm x) (G.ofVec.symm y))

lemma groupMap_ofVec (x : Vec d) : π.groupMap (G.ofVec x) = J.ofVec (π.toFun x) := rfl

lemma groupMap_lattice {x : G.Point} (h : x ∈ G.lattice) : π.groupMap x ∈ J.lattice :=
  π.lattice _ h

lemma groupMap_continuous (hc : Continuous π.toFun) : Continuous π.groupMap := hc

abbrev kernel : Subgroup G.Point := π.groupMap.ker

lemma mem_kernel (x : Vec d) : G.ofVec x ∈ π.kernel ↔ π.toFun x = 0 := Iff.rfl

lemma kernel_closed (hc : Continuous π.toFun) : IsClosed (π.kernel : Set G.Point) :=
  isClosed_eq (π.groupMap_continuous hc) continuous_const

lemma connected_kernel (hc : Continuous π.toFun) : IsConnected (π.kernel : Set G.Point) :=
  π.kernel_connected hc

theorem compact_kernel_cell (hc : Continuous π.toFun) :
    ∃ C : Set π.kernel, IsCompact C ∧ ∀ x : π.kernel,
      ∃ b ∈ G.lattice.comap π.kernel.subtype, x * b ∈ C := by
  obtain ⟨A,hA,hcell⟩ := G.group_cell
  let R := (π.groupMap '' A) ∩ π.groupMap '' (G.lattice : Set G.Point)
  have hR : R.Finite := by
    refine (J.finite_lattice (hA.image (π.groupMap_continuous hc))).subset ?_
    rintro y ⟨hy,b,hb,rfl⟩
    exact ⟨hy,π.groupMap_lattice hb⟩
  have lifts (y) (hy : y ∈ R) : ∃ a ∈ G.lattice, π.groupMap a = y := hy.2
  choose! b hb hb' using lifts
  let T := (fun z : G.Point × G.Point => z.1 * z.2⁻¹) '' (A ×ˢ (b '' R))
  have hT : IsCompact T :=
    (hA.prod (hR.image b).isCompact).image (continuous_fst.mul continuous_snd.inv)
  refine ⟨Subtype.val ⁻¹' T,
    (π.kernel_closed hc).isClosedEmbedding_subtypeVal.isCompact_preimage hT,fun x => ?_⟩
  obtain ⟨a,ha,hxa⟩ := hcell x.val
  have hx : π.groupMap x.val = 1 := x.property
  have he : π.groupMap (x.val*a) = π.groupMap a := by rw [map_mul,hx,one_mul]
  have hr : π.groupMap a ∈ R := ⟨⟨_,hxa,he⟩,⟨a,ha,rfl⟩⟩
  have hk : a * (b (π.groupMap a))⁻¹ ∈ π.kernel := by
    rw [kernel,MonoidHom.mem_ker,map_mul,map_inv,hb' _ hr,_root_.mul_inv_cancel]
  let z : π.kernel := ⟨_,hk⟩
  refine ⟨z,G.lattice.mul_mem ha (G.lattice.inv_mem (hb _ hr)),?_⟩
  exact ⟨(x.val*a,b (π.groupMap a)),⟨hxa,⟨_,hr,rfl⟩⟩,mul_assoc _ _ _⟩

theorem kernel_cocompact (hc : Continuous π.toFun) :
    CompactSpace (π.kernel ⧸ G.lattice.comap π.kernel.subtype) := by
  obtain ⟨C,hC,hR⟩ := π.compact_kernel_cell hc
  let L := G.lattice.comap π.kernel.subtype
  let p : π.kernel → π.kernel ⧸ L := QuotientGroup.mk
  have he : p '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨b,hb,hx⟩ := hR x
    exact ⟨x*b,hx,QuotientGroup.mk_mul_of_mem x hb⟩
  have hi : IsCompact (p '' C) := hC.image QuotientGroup.continuous_mk
  rw [he] at hi
  exact ⟨hi⟩

#print axioms connected_kernel
#print axioms kernel_cocompact
end Hom
end Model
end Cyclic.Orders.Nil
end
