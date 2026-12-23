import OrdersLayersFlagDifference
import Mathlib.Data.Fintype.Perm

/-! Expose the variable entering the first slot. Each of the
r+1 choices has exactly r! assignments of the remaining slots. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset Equiv
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

section
omit [AddCommGroup E] [Module ℝ E]

lemma head_base (x : E) (h : Fin r → E) (σ : Perm (Fin r)) :
    Fin.cons x h ∘ (Perm.decomposeFin.symm (0,σ)) = Fin.cons x (h ∘ σ) := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ i => simp

lemma head_edge (x : E) (h : Fin r → E) (σ : Perm (Fin r)) (i : Fin r) :
    Fin.cons x h ∘ (Perm.decomposeFin.symm (i.succ,σ)) =
      Fin.cons (h i) (Function.update h i x ∘ σ) := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    by_cases he : σ j = i
    · simp [he]
    simp [Equiv.swap_apply_def,he]

end

theorem permute (P : Form (r+1) E)
    (hs : ∀ (x : E) (h : Fin r → E) (σ : Perm (Fin r)),
      P (Fin.cons x (h ∘ σ)) = P (Fin.cons x h))
    (h : Fin r → E) (x : E) :
    linearPart P h x = (r.factorial:ℝ) *
      (P (Fin.cons x h) + ∑ i, P (Fin.cons (h i) (Function.update h i x))) := by
  rw [linearPart_eq]
  let f := fun σ : Perm (Fin (r+1)) => P (Fin.cons x h ∘ σ)
  have he : (∑ σ, f σ) = ∑ q : Fin (r+1) × Perm (Fin r), f (Perm.decomposeFin.symm q) :=
    (Fintype.sum_equiv Perm.decomposeFin.symm _ f (fun _ => rfl)).symm
  change (∑ σ, f σ) = _
  rw [he,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [f,head_base,head_edge,hs,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_add,mul_sum]

#print axioms permute
end Cyclic.Orders.Flag.Primitive
end
