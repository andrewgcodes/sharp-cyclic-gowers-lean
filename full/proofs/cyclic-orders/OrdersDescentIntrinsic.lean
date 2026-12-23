import OrdersDescentKernel

/-! The intrinsic compact factor and its sigma algebra, independent
of charts chosen on a quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module Topology
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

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

private theorem same_fibres {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ E : Y ≃ₜ Z, ∀ x, E (f x) = g x := by
  let F : C(X,Y) := ⟨f,hf.continuous⟩
  let H : C(X,Z) := ⟨g,hg.continuous⟩
  have hF : IsQuotientMap F := hf
  have hH : IsQuotientMap H := hg
  have hfh : Function.FactorsThrough H F := fun {x y} h => (he x y).mp h
  have hhf : Function.FactorsThrough F H := fun {x y} h => (he x y).mpr h
  let a : C(Y,Z) := hF.lift H hfh
  let b : C(Z,Y) := hH.lift F hhf
  have ha (x : X) : a (f x) = g x := DFunLike.congr_fun (hF.lift_comp H hfh) x
  have hb (x : X) : b (g x) = f x := DFunLike.congr_fun (hH.lift_comp F hhf) x
  have hl : Function.LeftInverse b a := by
    intro y
    obtain ⟨x,rfl⟩ := hf.surjective y
    rw [ha,hb]
  have hr : Function.RightInverse b a := by
    intro y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hb,ha]
  exact ⟨⟨⟨a,b,hl,hr⟩,a.continuous,b.continuous⟩,ha⟩


theorem quotient_chart (G : Model d) (K : Subgroup G.Point) [K.Normal]
    {W : Submodule ℚ (VecQ d)} (hK : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) :
    ∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
      ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x) := by
  let F : Vec d ≃ₜ G.Point := ⟨G.ofVec,continuous_id,continuous_id⟩
  have hq := (QuotientGroup.isQuotientMap_mk K).comp F.isQuotientMap
  have hw := (realSpace W).isQuotientMap_mkQ.comp G.expHomeo.symm.isQuotientMap
  apply same_fibres hq hw
  intro x y
  change QuotientGroup.mk (s := K) (G.ofVec x) = QuotientGroup.mk (G.ofVec y) ↔
    Submodule.Quotient.mk (p := realSpace W) (G.log x) = Submodule.Quotient.mk (G.log y)
  rw [Submodule.Quotient.eq,← G.logCoset_eq_iff K hK,Model.logCoset,Model.logCoset,
    G.exp_log,G.exp_log]

theorem quotientProj_quotient (G : Model d) (K : Subgroup G.Point) [K.Normal] :
    IsQuotientMap (quotientProj G K) :=
  (QuotientGroup.isQuotientMap_mk G.lattice).of_comp_isQuotientMap
    ((QuotientGroup.isQuotientMap_mk (quotientLattice G K)).comp
      (QuotientGroup.isQuotientMap_mk K))

theorem quotient_compact (G : Model d) (K : Subgroup G.Point) [K.Normal] :
    CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) := by
  have h := quotientProj_quotient G K
  have hc := isCompact_range h.continuous
  rw [h.surjective.range_eq] at hc
  exact ⟨hc⟩

namespace Model
namespace Hom
variable (π : G.Hom J)

lemma projected_discrete (hc : Continuous π.toFun) :
    DiscreteTopology (quotientLattice G π.kernel) := by
  let U := QuotientGroup.kerLift π.groupMap
  have hu : Continuous U := (QuotientGroup.isQuotientMap_mk π.kernel).continuous_iff.mpr
    (π.groupMap_continuous hc)
  have hl (z : quotientLattice G π.kernel) : U z.val ∈ J.lattice := by
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp z.property
    rw [← he]
    exact π.groupMap_lattice hx
  exact DiscreteTopology.of_continuous_injective
    (f := fun z : quotientLattice G π.kernel => (⟨U z.val,hl z⟩ : J.lattice))
    ((hu.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ he => Subtype.ext (QuotientGroup.kerLift_injective π.groupMap
      (congrArg Subtype.val he)))

end Hom

namespace Strict
variable {π : G.Hom J} (hπ : Strict π)

include hπ in
theorem projected_mem (x : G.Point) :
    QuotientGroup.mk (s := π.kernel) x ∈ quotientLattice G π.kernel ↔
      π.groupMap x ∈ J.lattice := by
  constructor
  · rintro ⟨u,hu,he⟩
    have eq : π.groupMap u = π.groupMap x := congrArg (QuotientGroup.kerLift π.groupMap) he
    exact eq ▸ π.groupMap_lattice hu
  intro h
  obtain ⟨u,hu,he⟩ := hπ.lattice (J.ofVec.symm (π.groupMap x)) h
  refine ⟨G.ofVec u,hu,QuotientGroup.kerLift_injective π.groupMap ?_⟩
  exact congrArg J.ofVec he

theorem projected_eq (x y : G.Space) :
    quotientProj G π.kernel x = quotientProj G π.kernel y ↔ hπ.induced x = hπ.induced y := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  obtain ⟨b,rfl⟩ := G.project_surjective y
  change QuotientGroup.mk (s := quotientLattice G π.kernel)
    (QuotientGroup.mk' π.kernel (G.ofVec a)) =
      QuotientGroup.mk (QuotientGroup.mk' π.kernel (G.ofVec b)) ↔
    QuotientGroup.mk (s := J.lattice) (π.groupMap (G.ofVec a)) =
      QuotientGroup.mk (π.groupMap (G.ofVec b))
  rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul,
    QuotientGroup.mk'_apply,hπ.projected_mem,map_mul,map_inv]

theorem projected_equiv :
    ∃ E : ((G.Point ⧸ π.kernel) ⧸ quotientLattice G π.kernel) ≃ₜ J.Space,
      ∀ x, E (quotientProj G π.kernel x) = hπ.induced x :=
  same_fibres (quotientProj_quotient G _) hπ.quotient_map hπ.projected_eq

theorem projected_sigma :
    quotientSigma G π.kernel = MeasurableSpace.comap hπ.induced
      (inferInstance : MeasurableSpace J.Space) := by
  obtain ⟨E,he⟩ := hπ.projected_equiv
  let Y := (G.Point ⧸ π.kernel) ⧸ quotientLattice G π.kernel
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hu : MeasurableEmbedding E := E.toMeasurableEquiv.measurableEmbedding
  have hm := hu.comap_eq
  rw [show hπ.induced = E ∘ quotientProj G π.kernel from (funext he).symm,
    ← MeasurableSpace.comap_comp, hm]
  rfl

end Strict
end Model

#print axioms quotient_chart
#print axioms Model.Hom.projected_discrete
#print axioms Model.Strict.projected_equiv
#print axioms Model.Strict.projected_sigma
end Cyclic.Orders.Nil
end
