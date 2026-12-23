import OrdersTestPadding

/-! Generate the test list one point at a time under the
assumption that no character is uniformly good. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)
variable [Nonempty W] {δ : ℝ} (A : I → Z m) (f : I → ℂ) (z : W → I)

def Accurate (v : Signal m) (n : ℕ) (δ : ℝ) :=
  4*(n:ℝ)*pr (fun w => δ < v.err (A (z w)) (f (z w))) ≤ 1

theorem chain (o : I)
    (h : ∀ a : Fin n → I, ∃ v : Signal m, (∀ j, v.err (A (a j)) (f (a j)) ≤ δ) ∧
      Accurate A f z v n δ)
    (hn : ∀ v : Signal m, ∃ i, (2+n)*(2*δ)+δ < v.err (A i) (f i))
    (k : ℕ) (hk : k ≤ n) :
    ∃ (a : ℕ → I) (v : ℕ → Signal m), ∀ i : ℕ, i < k →
      Accurate A f z (v i) n δ ∧
      (∀ j, j < i → (v i).err (A (a j)) (f (a j)) ≤ δ) ∧
      (2+n)*(2*δ)+δ < (v i).err (A (a i)) (f (a i)) := by
  induction k with
  | zero =>
    obtain ⟨v,_⟩ := h (fun _ => o)
    exact ⟨fun _ => o,fun _ => v,by simp⟩
  | succ k ih =>
    obtain ⟨a,v,hv⟩ := ih (by omega)
    obtain ⟨w,hw,hz⟩ := h (fun i => a i.val)
    obtain ⟨x,hx⟩ := hn w
    refine ⟨Function.update a k x,Function.update v k w,?_⟩
    intro i hi
    by_cases he : i=k
    · subst i
      rw [Function.update_self,Function.update_self]
      refine ⟨hz,fun j hj => ?_,hx⟩
      rw [Function.update_of_ne (by omega : j ≠ k)]
      exact hw ⟨j,by omega⟩
    rw [Function.update_of_ne he,Function.update_of_ne he]
    obtain ⟨h₁,h₂,h₃⟩ := hv i (by omega)
    refine ⟨h₁,fun j hj => ?_,h₃⟩
    rw [Function.update_of_ne (by omega : j ≠ k)]
    exact h₂ j hj

#print axioms chain
end Cyclic.Orders.Joint.Test
end
