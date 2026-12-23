import OrdersShortExactFourFlag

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

/-- A coordinate system on the part lost under the projection P.
The identity with the final projection is needed only on the lattice. -/
structure Block (Λ : Submodule ℤ E) (P : E →ₗ[ℝ] E) (ι : Type) [Fintype ι] where
  b : ι → E
  c : ι → E →ₗ[ℝ] ℝ
  mem : ∀ i, b i ∈ Λ
  kill : ∀ i, P (b i) = 0
  dual : ∀ i j, c i (b j) = if i = j then 1 else 0
  integer : ∀ i, ∀ x ∈ Λ, P x = 0 → ∃ z : ℤ, c i x = (z:ℝ)
  recov : ∀ x ∈ Λ, x - P x = ∑ i, c i x • b i

structure Budget (a : Block Λ P ι) (s : List ℝ) (D R : ℝ) : Prop where
  card : Fintype.card ι = s.length
  upper : ∀ M : ℝ, 0 ≤ M → (∀ y ∈ s, y ≤ M) → ∀ i, ‖a.b i‖ ≤ D*M
  lower : ∀ m : ℝ, 0 ≤ m → (∀ y ∈ s, m ≤ y) → ∀ i x, |a.c i x| * m ≤ D*‖x‖
  prod : ∀ i x, |a.c i x| * ‖a.b i‖ ≤ D^2*R*‖x‖

def Has (Λ : Submodule ℤ E) (P : E →ₗ[ℝ] E) (s : List ℝ) (D R : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : Block Λ P ι), Budget a s D R

lemma Budget.mono {a : Block Λ P ι} {D' : ℝ} (h : Budget a s D R)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (h' : D ≤ D') : Budget a s D' R := by
  refine ⟨h.card,?_,?_,?_⟩
  · intro M hm he i; exact (h.upper M hm he i).trans (by gcongr)
  · intro m hm he i x; exact (h.lower m hm he i x).trans (by gcongr)
  · intro i x; exact (h.prod i x).trans (by gcongr)

lemma Has.nil (Λ : Submodule ℤ E) (D R : ℝ) : Has Λ LinearMap.id [] D R := by
  refine ⟨Fin 0,inferInstance,⟨0,0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,fun x _ => by simp⟩,⟨by simp,fun _ _ _ i => i.elim0,fun _ _ _ i => i.elim0,fun i => i.elim0⟩⟩

lemma Has.one (p : Pivot Λ) (hD : 1 ≤ D) (hR : 1 ≤ R) : Has Λ p.proj [‖p.v‖] D R := by
  let a : Block Λ p.proj (Fin 1) :=
    ⟨fun _ => p.v,fun _ => p.φ,fun _ => p.mem,fun _ => p.kill,
      fun i j => by rw [if_pos (Subsingleton.elim i j)]; exact p.unit,
      fun _ _ hx hz => p.kernel hx hz,
      fun x _ => by simp [p.proj_eq]⟩
  refine ⟨_,_,a,⟨by simp,?_,?_,?_⟩⟩
  · intro M hm h i
    exact (h _ (List.mem_singleton_self _)).trans (le_mul_of_one_le_left hm hD)
  · intro m _ h i x
    exact (mul_le_mul_of_nonneg_left (h _ (List.mem_singleton_self _)) (abs_nonneg _)).trans
      ((p.bound x).trans (le_mul_of_one_le_left (norm_nonneg _) hD))
  · intro i x
    exact (p.bound x).trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hR))

end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
