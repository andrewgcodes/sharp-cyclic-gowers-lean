import OrdersShortExactFourDefs
import OrdersShortNearFourPivot
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

def image (Λ : Submodule ℤ E) (P : E →ₗ[ℝ] E) := Λ.map (P.restrictScalars ℤ)

lemma in_image {x : E} : x ∈ image Λ P ↔ ∃ y ∈ Λ, P y = x := Iff.rfl

lemma image_id (Λ : Submodule ℤ E) : image Λ LinearMap.id = Λ := by
  ext x; simp [in_image]

lemma image_comp (Λ : Submodule ℤ E) (P Q : E →ₗ[ℝ] E) :
    image Λ (Q.comp P) = image (image Λ P) Q := by
  ext x
  simp only [in_image,LinearMap.comp_apply]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨_,hy,rfl⟩,rfl⟩
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,hy,rfl⟩

inductive Flag : Submodule ℤ E → (E →ₗ[ℝ] E) → List ℝ → Prop
  | nil (L : Submodule ℤ E) : Flag L LinearMap.id []
  | step {L : Submodule ℤ E} {q : E →ₗ[ℝ] E} {l : List ℝ}
      (p : Pivot L) (h : ∀ x, ‖p.proj x‖ ≤ ‖x‖) (tail : Flag p.image q l) :
      Flag L (q.comp p.proj) (‖p.v‖ :: l)

lemma Flag.contract (h : Flag Λ P s) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  induction h generalizing x with
  | nil => exact le_rfl
  | step p hp _ ih => exact (ih (p.proj x)).trans (hp x)

lemma Flag.positive (h : Flag Λ P s) : ∀ x ∈ s, 0 < x := by
  induction h with
  | nil => simp
  | step p hp _ ih => simpa using And.intro p.pos ih

lemma Flag.split (h : Flag Λ P (s++t)) :
    ∃ U V : E →ₗ[ℝ] E, Flag Λ U s ∧ Flag (image Λ U) V t ∧ P = V.comp U := by
  induction s generalizing Λ P with
  | nil => exact ⟨LinearMap.id,P,.nil _,by rwa [image_id],rfl⟩
  | cons a s ih =>
    rw [List.cons_append] at h
    cases h with
    | step p hp h =>
      obtain ⟨U,V,hU,hV,rfl⟩ := ih h
      exact ⟨_,V,.step p hp hU,by rw [image_comp];exact hV,rfl⟩

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
open scoped RealInnerProductSpace

lemma orthogonal {L : Submodule ℤ F} (p : Pivot L) :
    ∃ q : Pivot L, ∀ x, ‖q.proj x‖ ≤ ‖x‖ := by
  let f := (‖p.v‖^2)⁻¹ • (innerₗ F p.v)
  have hp := p.pos
  have hv : f p.v = 1 := by
    change (‖p.v‖^2)⁻¹ * ⟪p.v,p.v⟫ = 1
    rw [real_inner_self_eq_norm_sq,inv_mul_cancel₀ (by positivity)]
  have hb (x : F) : |f x| *‖p.v‖ ≤ ‖x‖ := by
    change |(‖p.v‖^2)⁻¹ * ⟪p.v,x⟫| * ‖p.v‖ ≤ ‖x‖
    rw [abs_mul,abs_of_pos (by positivity : 0 < (‖p.v‖^2)⁻¹)]
    field_simp
    exact abs_real_inner_le_norm _ _
  refine ⟨⟨p.v,p.mem,hp,p.minimal,f,hv,hb⟩,fun x => ?_⟩
  change ‖x - f x • p.v‖ ≤ ‖x‖
  have he : ⟪x,p.v⟫ = f x * ‖p.v‖^2 := by
    rw [real_inner_comm]
    change _ = ((‖p.v‖^2)⁻¹ * ⟪p.v,x⟫) * ‖p.v‖^2
    field_simp
  have hs := norm_sub_sq_real x (f x • p.v)
  rw [real_inner_smul_right,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  nlinarith only [hs,sq_nonneg (f x*‖p.v‖),norm_nonneg x,norm_nonneg (x - f x • p.v)]

theorem complete_flag [FiniteDimensional ℝ F] {L : Submodule ℤ F}
    (h : LocallyFinite L) : ∃ P s, Flag L P s ∧ ∀ x ∈ L, P x = 0 := by
  induction hn : finrank ℝ (hull L) using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases h₀ : ∃ x ∈ L, x ≠ 0
    · obtain ⟨p,hp⟩ := orthogonal (pivot h h₀).some
      obtain ⟨P,s,hs,he⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt p.descent).trans_eq hn)
        (p.finite h) rfl
      exact ⟨_,_,.step p hp hs,fun x hx => he _ ((p.mem_image _).mpr ⟨_,hx,rfl⟩)⟩
    push Not at h₀
    exact ⟨_,_,.nil _,h₀⟩

end
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
