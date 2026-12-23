import OrdersShortNearFourPivot

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}

variable {r : ℕ}

structure System (Λ : Submodule ℤ E) (r : ℕ) where
  b : Fin r → E
  c : Fin r → E →ₗ[ℝ] ℝ
  mem : ∀ i, b i ∈ Λ
  coeff : ∀ i j, c i (b j) = if i=j then 1 else 0
  integer : ∀ x ∈ Λ, ∀ i, ∃ z : ℤ, c i x = (z:ℝ)
  reconstruct : ∀ x ∈ Λ, x = ∑ i, c i x • b i
  mass : ∀ x, ‖x‖ + (∑ i, |c i x| * ‖b i‖) ≤ (8:ℝ)^r * ‖x‖

namespace System
variable (s : System Λ r)

lemma hull_eq : hull Λ = Submodule.span ℝ (Set.range s.b) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rw [s.reconstruct x hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s.mem i)

lemma independent : LinearIndependent ℝ s.b := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h := congrArg (s.c i) ha
  simpa [map_sum,map_smul,s.coeff] using h

include s in
lemma rank : finrank ℝ (hull Λ) = r := by
  rw [s.hull_eq,finrank_span_eq_card s.independent,Fintype.card_fin]

lemma synth (x : E) (hx : x ∈ hull Λ) : x = ∑ i, s.c i x • s.b i := by
  unfold hull at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact s.reconstruct x hx
  | zero => simp
  | add x y _ _ ih ig =>
    simp only [map_add,add_smul,sum_add_distrib]
    exact congrArg₂ (· + ·) ih ig
  | smul a x _ ih =>
    simp only [map_smul,smul_eq_mul, mul_smul,← Finset.smul_sum]
    exact congrArg (a • ·) ih

lemma norm_pos (i : Fin r) : 0 < ‖s.b i‖ := by
  apply norm_pos_iff.mpr
  intro h
  have ht := s.coeff i i
  simp [h] at ht

theorem coord (i : Fin r) (x : E) : |s.c i x| * ‖s.b i‖ ≤ (2:ℝ)^(3*r)*‖x‖ := by
  rw [pow_mul,show (2:ℝ)^3 = 8 by norm_num]
  have ht := single_le_sum (s := univ) (f := fun j => |s.c j x| *‖s.b j‖)
    (fun j _ => by positivity) (mem_univ i)
  exact ht.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (s.mass x))

end System
end Reduction
end Cyclic.Orders.NearFour
end
