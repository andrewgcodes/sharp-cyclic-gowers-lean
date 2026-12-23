import SharpDenomGaugeReal

/-! Project the passive subspace modulo a specified rational flat
subspace and lift the retained coordinates back into the real kernel.
All linear coordinate maps preserve rational points. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))

open Module

theorem rational_projection {m : ℕ} {T K : Submodule ℚ (VecQ m)} (h : T ≤ K) :
    let k := finrank ℚ K - finrank ℚ T
    ∃ (π : VecQ m →ₗ[ℚ] VecQ k) (s : VecQ k →ₗ[ℚ] VecQ m),
      (∀ x, π (s x) = x) ∧ (∀ x, s x ∈ K) ∧
      (∀ x ∈ T, π x = 0) ∧ ∀ x ∈ K, x - s (π x) ∈ T := by
  intro k
  let F := T.comap K.subtype
  have hf : finrank ℚ F = finrank ℚ T := by
    rw [← Submodule.finrank_map_subtype_eq K,show F = T.comap K.subtype from rfl,
      Submodule.map_comap_subtype,inf_eq_right.mpr h]
  have hk : finrank ℚ (K ⧸ F) = k := by rw [Submodule.finrank_quotient,hf]
  let e := (Module.finBasisOfFinrankEq ℚ (K ⧸ F) hk).equivFun
  let g := e.toLinearMap.comp F.mkQ
  have hg : Function.Surjective g := e.surjective.comp F.mkQ_surjective
  obtain ⟨s,hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  obtain ⟨r,hr⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  have hs' (x) : g (s x) = x := LinearMap.congr_fun hs x
  have hr' (x : K) : r x.val = x := LinearMap.congr_fun hr x
  have hg' (x : K) : g x = 0 ↔ x.val ∈ T := by
    change e (F.mkQ x) = 0 ↔ x ∈ F
    exact (e.injective.eq_iff' (map_zero _)).trans (Submodule.Quotient.mk_eq_zero F)
  refine ⟨g.comp r,K.subtype.comp s,fun x => ?_,fun x => (s x).property,?_,?_⟩
  · exact (congrArg g (hr' (s x))).trans (hs' x)
  · intro x hx
    let y : K := ⟨x,h hx⟩
    exact (congrArg g (hr' y)).trans ((hg' y).mpr hx)
  · intro x hx
    let y : K := ⟨x,hx⟩
    have he : g y = g (r x) := (congrArg g (hr' y)).symm
    apply (hg' (y-s (g (r x)))).mp
    rw [map_sub,hs',he,sub_self]

theorem passive_projection {Tf : Submodule ℚ (VecQ (count G 1))}
    (h : Tf ≤ (Mrat G χ).ker) :
    Nonempty (PassiveProjection G χ Tf (finrank ℚ (Mrat G χ).ker - finrank ℚ Tf)) := by
  obtain ⟨π,s,hr,hs,hπ,hres⟩ := rational_projection h
  refine ⟨⟨extendQ π,extendQ s,fun x => ⟨_,extendQ_apply _ x⟩,
    fun x => ⟨_,extendQ_apply _ x⟩,extendQ_right hr,?_,?_,?_⟩⟩
  · intro x
    have he : (extendQ s).range ≤ kernel G χ := by
      rw [extendQ_range,← kernel_realSpace]
      apply realSpace_mono
      rintro _ ⟨y,rfl⟩
      exact hs y
    exact he (LinearMap.mem_range_self _ _)
  · have he : realSpace Tf ≤ (extendQ π).ker := by
      apply realSpace_le
      intro x hx
      rw [LinearMap.mem_ker,extendQ_apply,hπ _ hx,realQ_zero]
    exact fun x hx => LinearMap.mem_ker.mp (he hx)
  · let D := LinearMap.id - (extendQ s).comp (extendQ π)
    have he : kernel G χ ≤ (realSpace Tf).comap D := by
      rw [← kernel_realSpace]
      apply realSpace_le
      intro x hx
      rw [Submodule.mem_comap]
      change realQ x - extendQ s (extendQ π (realQ x)) ∈ _
      rw [extendQ_apply,extendQ_apply,← realQ_sub]
      exact realSpace_mem (hres x hx)
    exact fun x hx => he hx

theorem PassiveProjection.unit {Tf : Submodule ℚ (VecQ (count G 1))} {k : ℕ}
    (P : PassiveProjection G χ Tf k) (i : Fin k) :
    ∃ y ∈ (Mrat G χ).ker, P.lift (axis i 1) = realQ y := by
  obtain ⟨y,hy⟩ := P.lift_rat (Pi.single i 1)
  rw [realQ_unit] at hy
  exact ⟨y,(realQ_kernel G χ y).mp (hy ▸ P.in_kernel _),hy⟩

#print axioms rational_projection
#print axioms passive_projection
#print axioms PassiveProjection.unit
end Cyclic.Sharp.Vertical
end
