import OrdersDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Choose integer weights outside a finite collection of rational
hyperplanes. There is no height restriction on the weights. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false

variable {H I J : Type} {k d N : ℕ}

theorem scalar_exact [AddCommGroup H] {q : H → I → ℤ} (f : (I → ℤ) →+ ℤ)
    {x : Params k H} (h : alt (fun w => q (slot w x)) = 0) :
    alt (fun w => f (q (slot w x))) = 0 := by
  simpa only [alt,map_sum,map_zsmul,map_zero] using congrArg f h

namespace Packing
variable [Fintype I]

def dot (w : I → ℤ) := Fintype.linearCombination ℚ (fun i => (w i : ℚ))

def pack (w : I → ℤ) : (I → ℤ) →+ ℤ :=
  (Fintype.linearCombination ℤ w).toAddMonoidHom

theorem dot_int (w q : I → ℤ) :
    dot w (fun i => (q i : ℚ)) = (pack w q : ℚ) := by
  simp [dot,pack,Fintype.linearCombination_apply]

theorem adjust (w : I → ℤ) (i : I) (t : ℤ) (v : I → ℚ) :
    dot (w + Pi.single i t) v = dot w v + v i * t := by
  simp [dot,Fintype.linearCombination_apply,Pi.single_apply,mul_add,Finset.sum_add_distrib]

theorem avoid (s : Finset (I → ℚ)) :
    ∃ w : I → ℤ, ∀ v ∈ s, dot w v = 0 → v = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v s _ ih =>
    obtain ⟨w,hw⟩ := ih
    by_cases hv : v = 0
    · refine ⟨w,fun u hu he => ?_⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact hv
      · exact hw u hu he
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let bad (u : I → ℚ) := ⌊-dot w u / u i⌋
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((insert v s).image bad)
    refine ⟨w + Pi.single i t,fun u hu he => ?_⟩
    rw [adjust] at he
    by_cases hui : u i = 0
    · rw [hui,zero_mul,add_zero] at he
      rcases mem_insert.mp hu with rfl | hu
      · exact (hi hui).elim
      · exact hw _ hu he
    have hq : -dot w u / u i = (t:ℚ) := (div_eq_iff hui).mpr (by linarith)
    exact (ht (mem_image.mpr ⟨u,hu,by simp [bad,hq]⟩)).elim

theorem avoid_family {A : Type} [Fintype A] (P : A → (I → ℚ) → Prop) :
    ∃ w : I → ℤ, ∀ a, (∀ v, P a v → dot w v = 0) → ∀ v, P a v → v = 0 := by
  have hex (a) : ∃ v, (∃ u, P a u ∧ u ≠ 0) → P a v ∧ v ≠ 0 := by
    by_cases h : ∃ u, P a u ∧ u ≠ 0
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose v hv using hex
  obtain ⟨w,hw⟩ := avoid (univ.image v)
  refine ⟨w,fun a h u hu => ?_⟩
  by_contra hn
  obtain ⟨hp,hne⟩ := hv a ⟨u,hu,hn⟩
  exact hne (hw (v a) (mem_image_of_mem _ (mem_univ _)) (h _ hp))

end Packing
end Cyclic.Orders.Companion
end
