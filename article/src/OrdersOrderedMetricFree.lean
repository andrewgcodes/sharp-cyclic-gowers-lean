import OrdersOrderedMetricRelation

/-! The projected free coordinate uses the original short input.
A basis of its actual values produces bounded reconstruction equations
in the coordinate model, even for an unrestricted readout. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Resolve
open Short Denom.Exact Network.RankBound

variable [AddCommGroup V] [Module ℚ V] {t d e k : ℕ} {B : Balls V}
  {P : Fin e → V}

theorem cost32 (hL : 2 ≤ L) : L + L^30 + 1 ≤ L^32 := by
  have h₁ := Nat.le_self_pow (by decide : 30 ≠ 0) L
  have h₂ := Nat.mul_le_mul_left (L^30) (Nat.pow_le_pow_left hL 2)
  rw [show L^32 = L^30*L^2 by ring]
  omega

theorem relation_output (hB : Lift.Stable B) (hL : 2 ≤ L) (hk : k ≤ L)
    {c : Fin k → ℚ} (hc : SmallVec (2^(L^6)) c) (U : (Fin d → ℚ) →ₗ[ℚ] V)
    {v : Fin d → ℚ} {w : Fin k → Fin d → ℚ}
    (hv : SmallVec (2^L) v) (hw : ∀ i, SmallVec (2^L) (w i))
    {F : V} {G : Fin k → V} (he : ∑ i, c i • G i = F)
    (hf : Thick B t (RBox L P) (F - U v))
    (hg : ∀ i, Thick B t (RBox L P) (G i - U (w i))) :
    SmallVec (2^(L^32)) (v - ∑ i, c i • w i) ∧
    Thick B (L^32*t) (RBox (L^32) P) (U (v - ∑ i, c i • w i)) := by
  have h6 : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have h30 := std_combo (hL.trans h6) (hk.trans h6) hc w (fun i => (hw i).bits_mono h6)
  rw [← pow_mul] at h30
  have hh := combo_thick hB (hL.trans h6) (hk.trans h6) hc
    (f := fun i => G i-U (w i)) (P := P) (t := t)
    (fun i => (hg i).mono le_rfl (fun _ h => h.mono h6))
  rw [← pow_mul,show 6*5 = (30:ℕ) by decide] at hh
  constructor
  · rw [sub_eq_add_neg]
    exact (standard _).mp (RBox.mono (RBox.add ((standard _).mpr hv)
      (RBox.neg ((standard _).mpr h30))) (cost32 hL))
  · have h := thick_diff hh hf
    simp only [smul_sub,sum_sub_distrib,he] at h
    rw [map_sub,map_sum]
    simp only [map_smul]
    rw [sub_sub_sub_cancel_left] at h
    apply h.mono
    · have hsize : k+1 ≤ L^32 := by have := cost32 hL;omega
      simpa only [one_mul,add_mul] using Nat.mul_le_mul_right t hsize
    · intro _ h
      exact h.mono (by have := cost32 hL;omega)

variable [AddCommGroup H]
theorem free (hB : Lift.Stable B) (hL : 2 ≤ L)
    {F : H → Row r H V} (hf : ShortX L n F)
    (U : (Fin d → ℚ) →ₗ[ℚ] V) (T : H → Row r H (Fin d → ℚ))
    (ht : ∀ x z, SmallVec (2^L) (T x z))
    (he : ∀ x z, Thick B t (RBox L P) (F x z - U (T x z)))
    (π : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (hp : ∀ v, SmallVec (2^(L^32)) v → Thick B (L^32*t) (RBox (L^32) P) (U v) → π v = 0) :
    ShortX L n (fun x z => π (T x z)) := by
  obtain ⟨a,ha,Y,M,hY,hy,hf⟩ := hf
  obtain ⟨k,hk,u,A,hA,hu⟩ := basis_map hL ha Y hy
  let W := fun i z => π (T (u i) z)
  let D := (Fintype.linearCombination ℚ W).comp A
  refine ⟨a,ha,Y,D,hY,hy,fun x => ?_⟩
  have hx : ∑ i, A (Y x) i • F (u i) = F x := by
    simp only [hf,← map_smul,← map_sum]
    exact congrArg M (hu _ (Submodule.subset_span (Set.mem_range_self x)))
  funext z
  have hh : ∑ i, A (Y x) i • F (u i) z = F x z := by
    simpa only [Finset.sum_apply,Pi.smul_apply] using congrFun hx z
  have hb := relation_output hB hL (hk.trans ha) (hA _ (hy x)) U (w := fun i => T (u i) z)
    (ht x z) (fun _ => ht _ _) hh (he x z) (fun _ => he _ _)
  have h := hp _ hb.1 hb.2
  rw [map_sub,sub_eq_zero,map_sum] at h
  simp only [map_smul] at h
  simpa only [D,W,LinearMap.comp_apply,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply]
    using h

theorem short_regular {F : H → V} (hf : ShortX L n F) : Regular n F := by
  obtain ⟨_,_,Y,M,hY,_,h⟩ := hf
  rw [funext h]
  exact hY.map M

end Resolve
end Cyclic.Orders.Coefficients
end
