import OrdersDenomDefs

/-! A rational subspace and an arbitrary real offset fit in a real
space of at most one higher dimension after a rational-linear map. -/

noncomputable section
namespace Cyclic.Orders.Whitening
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup V] [Module ℚ V] {m R : ℕ}

theorem shifted_space (T : V →ₗ[ℚ] WhiteSpace R) (b : WhiteSpace R)
    (U : Submodule ℚ V) [Module.Finite ℚ U] :
    ∃ W : Submodule ℝ (WhiteSpace R), finrank ℝ W ≤ finrank ℚ U + 1 ∧
      ∀ x ∈ U, T x + b ∈ W := by
  let a := Module.finBasis ℚ U
  let g : Option (Fin (finrank ℚ U)) → WhiteSpace R :=
    fun j => j.elim b (fun i => T (a i).val)
  let W := Submodule.span ℝ (Set.range g)
  refine ⟨W,?_,fun x hx => W.add_mem ?_ (Submodule.subset_span ⟨none,rfl⟩)⟩
  · exact (finrank_range_le_card (R := ℝ) g).trans_eq (by simp)
  · let y : U := ⟨x,hx⟩
    have he : T x = ∑ i, (a.repr y i : ℝ) • T (a i).val := by
      have h := congrArg (T.comp U.subtype) (a.sum_repr y)
      simpa only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply,
        Rat.cast_smul_eq_qsmul] using h.symm
    rw [he]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨some i,rfl⟩)

variable [AddCommGroup H] {q : H → V}

theorem difference (T : V →ₗ[ℚ] WhiteSpace R) (b : Fin m → WhiteSpace R)
    {B : H → H → Prop} {L R₀ : ℕ} (h : DiffList q B L R₀) (i j : Fin m) (u : H) :
    ∃ W : Fin L → Submodule ℝ (WhiteSpace R),
      (∀ t, finrank ℝ (W t) ≤ R₀+1) ∧
        ∀ x, B u x → ∃ t, (T (q (x+u)) - b j) - (T (q x) - b i) ∈ W t := by
  obtain ⟨U,hf,hr,hx⟩ := h u
  have he (t : Fin L) := @shifted_space V _ _ R T (b i - b j) (U t) (hf t)
  choose W hW hw using he
  refine ⟨W,fun t => (hW t).trans (Nat.add_le_add_right (hr t) 1),fun x hB => ?_⟩
  obtain ⟨t,ht⟩ := hx x hB
  refine ⟨t,?_⟩
  rw [show T (q (x+u)) - b j - (T (q x) - b i) = T (q (x+u) - q x) + (b i - b j)
    by rw [map_sub]; abel]
  exact hw t _ ht

#print axioms shifted_space
#print axioms difference
end Cyclic.Orders.Whitening
end
