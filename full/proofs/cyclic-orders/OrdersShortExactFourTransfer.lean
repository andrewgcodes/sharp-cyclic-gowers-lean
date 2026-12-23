import OrdersShortExactFourNorm
import OrdersShortExactFourRatios

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

def distortion (d q : ℕ) := ((d:ℝ)+1)^2 * loss d q

theorem from_space [FiniteDimensional ℝ E] {d q : ℕ} (hL : LocallyFinite Λ)
    (hd : finrank ℝ (hull Λ) = d) (hq : d ≤ 2^q) :
    ∃ (β : Fin d → E) (c : E →ₗ[ℝ] Vec d),
      (∀ i, β i ∈ Λ) ∧ (∀ x ∈ Λ, ∀ i, ∃ m : ℤ, c x i = (m:ℝ)) ∧
      (∀ x ∈ hull Λ, x = ∑ i, c x i • β i) ∧
      (∀ i, 0 < ‖β i‖) ∧ (∀ i x, |c x i| * ‖β i‖ ≤ distortion d q * ‖x‖) ∧
      (∀ i j, c (β j) i = if i = j then 1 else 0) := by
  have ht := compare_norm (hull Λ)
  rw [hd] at ht
  obtain ⟨f,hf,hg⟩ := ht
  let U := Λ.map (f.restrictScalars ℤ)
  have hu (y : Space d) : y ∈ U ↔ ∃ x ∈ Λ, f x = y := Iff.rfl
  have inj {x y : E} (hx : x ∈ hull Λ) (hy : y ∈ hull Λ) (h : f x = f y) : x = y := by
    have hb := hg (x-y) ((hull Λ).sub_mem hx hy)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hU : LocallyFinite U := by
    intro r
    apply ((hL (((d:ℝ)+1)*r)).image f).subset
    rintro y ⟨hy,hy'⟩
    obtain ⟨x,hx,rfl⟩ := (hu y).mp hy
    exact ⟨_,⟨hx,(hg x (Submodule.subset_span hx)).trans
      (mul_le_mul_of_nonneg_left hy' (by positivity))⟩,rfl⟩
  have hr : finrank ℝ (hull U) = d := by
    have he : hull U = (f.comp (hull Λ).subtype).range := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
      unfold hull
      rw [Submodule.map_span]
      rfl
    have hi : Function.Injective (f.comp (hull Λ).subtype) := by
      intro x y h
      exact Subtype.ext (inj x.property y.property h)
    rw [he,LinearMap.finrank_range_of_inj hi,hd]
  obtain ⟨v,c,hv,hc,he,hb,hδ⟩ := euclidean hU hr hq
  choose b hm hw using fun i => (hu _).mp (hv i)
  let l : E →ₗ[ℝ] Vec d := LinearMap.pi fun i => (c i).comp f
  have hl (x : E) (i) : l x i = c i (f x) := rfl
  refine ⟨b,l,hm,fun x hx => hc _ ((hu _).mpr ⟨_,hx,rfl⟩),?_,?_,?_,?_⟩
  · intro x hx
    have hy : f x ∈ hull U := by
      unfold hull
      rw [show (U:Set (Space d)) = f '' (Λ:Set E) from rfl,← Submodule.map_span]
      exact ⟨_,hx,rfl⟩
    apply inj hx ((hull Λ).sum_mem fun i _ => (hull Λ).smul_mem _ (Submodule.subset_span (hm i)))
    simpa only [map_sum,map_smul,hl,hw] using he _ hy
  · intro i
    apply norm_pos_iff.mpr
    intro hz
    have h := hδ i i
    rw [← hw,hz,map_zero,map_zero,if_pos rfl] at h
    exact zero_ne_one h
  · intro i x
    have hs := hg (b i) (Submodule.subset_span (hm i))
    have hp : 0 ≤ loss d q := by unfold loss;positivity
    rw [hw] at hs
    rw [hl,distortion]
    calc
      _ ≤ |c i (f x)| * (((d:ℝ)+1)*‖v i‖) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = ((d:ℝ)+1) * (|c i (f x)| * ‖v i‖) := by ring
      _ ≤ ((d:ℝ)+1) * (loss d q * (((d:ℝ)+1)*‖x‖)) :=
        mul_le_mul_of_nonneg_left ((hb i _).trans (mul_le_mul_of_nonneg_left (hf x) hp)) (by positivity)
      _ = _ := by ring
  · intro i j
    rw [hl,hw,hδ]

#print axioms from_space
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
