import OrdersCoordVariableRow

/-! Permutation comparison uses the same row theorem after relabelling
the second family of vertices. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset Cube Propagate
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def axes (H : Type) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Params k H) where
  toFun c := (c.1 ∘ σ, c.2)
  invFun c := (c.1 ∘ σ.symm, c.2)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

lemma slot_axes (σ : Equiv.Perm (Fin k)) (c : Params k H) (w : Word k) :
    slot w (axes H σ c) = slot (σ.finsetCongr w) c := by
  simp only [axes,Equiv.coe_fn_mk,Equiv.finsetCongr_apply,Moments.slot_eq,sum_map]
  rfl

lemma alt_axes (σ : Equiv.Perm (Fin k)) (g : H → ℝ) (c : Params k H) :
    alt (fun w => g (slot w (axes H σ c))) = alt (fun w => g (slot w c)) := by
  refine Fintype.sum_equiv σ.finsetCongr _ _ ?_
  intro w
  simp only [slot_axes,Equiv.finsetCongr_apply,card_map]

lemma eval_axes (σ : Equiv.Perm (Fin k)) (P : Word k → H → ℝ) (c : Params k H) :
    eval (P ∘ σ.finsetCongr) (axes H σ c) = eval P c := by
  refine Fintype.sum_equiv σ.finsetCongr _ _ ?_
  intro w
  rw [slot_axes]
  rfl

lemma row_axes (σ : Equiv.Perm (Fin k)) (P : Word k → V) (u : Word k) :
    row (P ∘ σ.finsetCongr) u = row P (u.map σ.toEmbedding) := by
  refine Fintype.sum_equiv σ.finsetCongr _ _ ?_
  intro w
  simp only [Function.comp_apply,Equiv.finsetCongr_apply,map_subset_map]

theorem perm_pattern (k j a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ σ : Equiv.Perm (Fin k), ∀ (A P : Word k → Domain p a b → ℝ),
      (∀ w, NP j L (A w)) → (∀ w, NP j L (P w)) →
      eps L ≤ pr (fun c => eval A (axes _ σ c) = eval P c) →
      ∀ u : Word k, u.card ≤ j →
        (npBalls _ (j-1) (L^C)).near (L^C) (row A u - row P (u.map σ.toEmbedding)) := by
  obtain ⟨r,_,h⟩ := row_pattern k j a b hj he
  obtain ⟨C,hC,hsize⟩ := (Rate.self.add Rate.self).pow r
  refine ⟨C,hC,?_⟩
  intro L hL
  have hle := Nat.le_add_right L L
  obtain ⟨R,hR⟩ := h _ (hL.trans hle)
  refine ⟨R,?_⟩
  intro p inst hp σ A P hA hP hpr u hu
  let T := A - P ∘ σ.finsetCongr
  have ht (w) : NP j (L+L) (T w) := (hA w).sub (hP _)
  have hq : eps (L+L) ≤ pr (fun c => eval T c = 0) := by
    rw [← Moments.pr_iso (axes _ σ)]
    simp only [T,eval_sub,eval_axes,sub_eq_zero]
    exact (eps_le hle).trans hpr
  have hr := hR hp T ht hq u hu
  rw [show T = A - P ∘ σ.finsetCongr from rfl,row_sub,row_axes] at hr
  exact near_mono hr (hsize L hL)

#print axioms perm_pattern
end Cyclic.Orders.Agreement.Variable
