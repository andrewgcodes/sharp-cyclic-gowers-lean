import OrdersBracketFlagJoint
import OrdersBracketFlagDefs

/-! Iterate rescaling with a common finite sample space. Nested
products are flattened by a fixed bijection at each step, without
choosing a translate depending on either function. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

def flatten (w : Fin l → ZMod p) (v : Fin m → ZMod p) : Fin (l*m) → ZMod p :=
  fun i => w (finProdFinEquiv.symm i).1 + v (finProdFinEquiv.symm i).2

lemma flatten_eq (g : ZMod p → ℂ) (w : Fin l → ZMod p) (v : Fin m → ZMod p) :
    translates (translates g v) w = translates g (flatten w v) := by
  funext x
  unfold translates
  rw [← Fintype.prod_prod_type (fun ij : Fin l × Fin m => g (x+w ij.1+v ij.2))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun ij => by simp [flatten,add_assoc]

variable [Fact (Nat.Prime p)]

theorem rescale_all (hr : 0 < r) (c : X p r) (hc : ∀ i, c i ≠ 0)
    (l : Fin r → ℕ) (hl : ∀ i, 0 < l i) (k : ZMod p) (hk : ∀ i, k * l i = c i)
    (s : Finset (Fin r)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (v : Ω → Fin (∏ i ∈ s, l i) → ZMod p),
      ∀ (f : ZMod p → ℂ), Bdd f → ∀ (g : ZMod p → ℂ),
        joint c f g ^ (∏ i ∈ s, l i) ≤
          𝔼 ω, joint (fun i => if i ∈ s then k else c i) f (translates g (v ω)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,pow_one,notMem_empty,if_false]
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ => 0,fun f _ g => ?_⟩
    have he : translates g (fun _ : Fin 1 => 0) = g := by funext x; simp [translates]
    simp only [he,Fintype.expect_const,le_refl]
  | @insert i s hi ih =>
    obtain ⟨Ω,ii,nn,v,hv⟩ := ih
    let C := fun j => if j ∈ s then k else c j
    have he : C i = c i := if_neg hi
    have hu : Function.update C i k = fun j => if j ∈ insert i s then k else c j := by
      funext j
      by_cases hj : j = i <;> simp [C,hj]
    rw [prod_insert hi]
    refine ⟨Ω × (Fin (l i) → ZMod p),inferInstance,inferInstance,
      fun z => flatten z.2 (v z.1),fun f hf g => ?_⟩
    rw [pow_mul,pow_right_comm,← hu,← univ_product_univ,expect_product]
    refine (pow_le_pow_left₀ (pow_nonneg (joint_nn hr _ _ _) _) (hv f hf g) _).trans ?_
    refine (expect_power (fun ω => joint C f (translates g (v ω)))
      (fun _ => joint_nn hr _ _ _) (hl i)).trans ?_
    refine expect_le_expect fun ω _ => ?_
    simp only [← flatten_eq]
    exact joint_shift i C hf _ (he.symm ▸ hc i) (hl i)
      (show k * l i = C i by rw [hk,he])

theorem common (hr : 0 < r) (hp : r < p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (v : Ω → Fin (copiesDiag r) → ZMod p),
      ∀ (f : ZMod p → ℂ), Bdd f → ∀ (g : ZMod p → ℂ),
        joint (r := r) slope f g ^ copiesDiag r ≤
          𝔼 ω, joint (fun _ : Fin r => commonSlope r) f (translates g (v ω)) := by
  have h := rescale_all hr slope (slope_ne hp) multiplicity multiplicity_pos
    (commonSlope r) (commonSlope_mul hp) univ
  rw [copiesDiag_eq hr] at h
  simpa only [mem_univ,if_true] using h

#print axioms rescale_all
#print axioms common
end Diag
end Cyclic.Orders.Flag
end
