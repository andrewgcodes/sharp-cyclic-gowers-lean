import OrdersDropNearFourDualTent
import SharpGowersTwistCube

/-! Work only in the real span of the period subgroup. The isomorphism
with a standard torus has no quantitative conditioning requirement. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}

lemma torus_map (d : ℕ) : Topology.IsQuotientMap (Sharp.Ext.torus (d:=d)) := by
  have ho : IsOpenMap (Sharp.Ext.torus (d:=d)) := by
    have hop : ∀ _ : Fin d, IsOpenMap (quotient : ℝ → UnitAddCircle) :=
      fun _ => QuotientAddGroup.isOpenMap_coe
    exact IsOpenMap.piMap (f:=fun _ : Fin d => (quotient : ℝ → UnitAddCircle))
      hop (Eventually.of_forall fun _ => QuotientAddGroup.mk'_surjective _)
  refine ho.isQuotientMap (continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)) ?_
  intro x
  exact ⟨Sharp.Ext.rep x,Sharp.Ext.torus_rep x⟩

lemma zero_iff (x : Vec d) :
    Sharp.Ext.torus x = 0 ↔ ∀ i, ∃ m : ℤ, x i = m := by
  constructor
  · intro h i
    have hi : (↑(x i) : UnitAddCircle) = 0 := congrFun h i
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hi
    exact ⟨m,by rw [zsmul_eq_mul,mul_one] at hm; exact hm.symm⟩
  · intro h
    funext i
    obtain ⟨m,hm⟩ := h i
    change quotient (x i) = 0
    rw [hm,quot_int]

variable [FiniteDimensional ℝ E]

lemma discrete (Λ : AddSubgroup E) (hR : 0 < R)
    (h : ∀ z ∈ Λ, ‖z‖ ≤ R → z = 0) (b : ℝ) :
    {z : E | z ∈ Λ ∧ ‖z‖ ≤ b}.Finite := by
  obtain ⟨S,_,hs,hcov⟩ := (isCompact_closedBall (0:E) b).finite_cover_balls (half_pos hR)
  let T := {z : E | z ∈ Λ ∧ ‖z‖ ≤ b}
  have hv (z : E) : ∃ x : E, z ∈ T → x ∈ S ∧ dist z x < R/2 := by
    by_cases hz : z ∈ T
    · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp
        (hcov (show z ∈ _root_.Metric.closedBall (0:E) b by
          rw [_root_.Metric.mem_closedBall,dist_zero_right]; exact hz.2))
      obtain ⟨hx,hx'⟩ := Set.mem_iUnion.mp hx
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using hv
  refine Set.Finite.of_injOn (f:=f) (fun x hx => (hf x hx).1) ?_ hs
  intro x hx y hy he
  apply sub_eq_zero.mp
  apply h _ (Λ.sub_mem hx.1 hy.1)
  rw [←dist_eq_norm]
  refine (dist_triangle_right x y (f x)).trans ?_
  have hy' := (hf y hy).2
  rw [← he] at hy'
  linarith only [(hf x hx).2,hy']

def plane (Λ : AddSubgroup E) : Submodule ℝ E := Submodule.span ℝ (Λ : Set E)

lemma chart (Λ : AddSubgroup E) (hR : 0 < R) (h : ∀ z ∈ Λ, ‖z‖ ≤ R → z = 0) :
    ∃ A : Chart (plane Λ) (finrank ℝ (plane Λ)) R,
      ∀ z : plane Λ, z.val ∈ Λ → ∀ m, ∃ k : ℤ, A.mode m z = k := by
  let V := plane Λ
  let r := finrank ℝ V
  obtain ⟨β,B,hβ,hB,hrec,_,_,hδ⟩ := reduced (r:=r) Λ.toIntSubmodule (discrete Λ hR h) rfl
  let L := B.comp V.subtype
  have hL : Function.Surjective L := by
    intro u
    have hs : ∀ i, β i ∈ V := fun i => Submodule.subset_span (hβ i)
    refine ⟨⟨∑ i, u i • β i, V.sum_mem fun i _ => V.smul_mem _ (hs i)⟩,?_⟩
    change B (∑ i, u i • β i) = u
    ext i
    simp [map_sum,Finset.sum_apply,hδ,mul_ite]
  let q : V →+ Torus r := AddMonoidHom.mk' (fun z => Sharp.Ext.torus (L z))
    (fun x y => by rw [map_add,Sharp.Ext.torus_add])
  have hq : Topology.IsQuotientMap q := (torus_map r).comp
    ((L.isOpenMap_of_finiteDimensional hL).isQuotientMap L.continuous_of_finiteDimensional hL)
  let Y : Sharp.Z r → V →ₗ[ℝ] ℝ := fun m =>
    ∑ i, (m i:ℝ) • ((LinearMap.proj i).comp L)
  have hy (m z) : Y m z = ∑ i, (m i:ℝ)*L z i := by
    simp only [Y,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,smul_eq_mul]
  refine ⟨⟨q,hq,?_,hR,Y,?_⟩,?_⟩
  · intro z hz hn
    have hz' := (zero_iff (L z)).mp hz
    choose c hc using hz'
    apply Subtype.ext
    apply h _ _ hn
    change z.val ∈ Λ
    rw [hrec z.val z.property]
    apply Λ.sum_mem
    intro i _
    change L z i • β i ∈ Λ
    rw [hc,Int.cast_smul_eq_zsmul]
    exact Λ.zsmul_mem (hβ i) _
  · intro m z
    change mFourier m (Sharp.Ext.torus (L z)) = phase (Y m z)
    rw [Sharp.Twist.mFourier_dot,hy]
    unfold Gowers.e phase Sharp.Twist.dot
    push_cast
    congr 1
    ring
  · intro z hz m
    choose c hc using hB z.val hz
    refine ⟨∑ i, m i*c i,?_⟩
    change Y m z = _
    simp only [hy,L,LinearMap.comp_apply,Submodule.subtype_apply,hc,Int.cast_sum,Int.cast_mul]
    rfl

end Cyclic.Orders.NearFour.Metric.Dual
end
