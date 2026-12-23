import OrdersVariableDefs
import OrdersCoefficientsHeight

/-! Reverse recovery separates the dyadic density parameter n from
the description length L, including the final zero-weight step. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}

def Reverse (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L → ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
    eps n ≤ Cube.pr (exactCube (d:=k) A q) → Layered k j L A q →
      ∃ f, NP (k-1) (L^C) f ∧ eps (C*n) ≤ Cube.pr (fun x => A x ∧ q x = f x)

namespace Recovery

def Step (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L → ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
    eps n ≤ Cube.pr (exactCube (d:=k) A q) → Layered k j L A q →
    ∃ S : Domain p a b → Prop, (∀ x, S x → A x) ∧
      eps (C*n) ≤ Cube.pr (exactCube (d:=k) S q) ∧ Layered k (j-1) (L^C) S q

lemma choice_increase {T : H → H → ℝ} (hT : Choice j L T) (hl : L ≤ M) : Choice j M T := by
  obtain ⟨S,hS,hf,hx⟩ := hT
  exact ⟨S,hS.trans (Nat.pow_le_pow_right (by decide) hl),fun u hu => (hf u hu).mono hl,hx⟩

lemma layered_increase {A : H → Prop} {q : H → ℝ} (h : Layered k j L A q)
    (hl : L ≤ M) : Layered k j M A q := by
  obtain ⟨N,T,hN,hT,he⟩ := h
  exact ⟨N,T,hN.mono hl,choice_increase hT hl,he⟩

lemma product_budget (hn : n ≤ L) (hL : 2 ≤ L) (c : ℕ) : c*n ≤ L^(c+1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL c)) hn

theorem combine (h : Step k (j+1) a b) (ih : Reverse k j a b) : Reverse k (j+1) a b := by
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨v,hv,ht⟩ := ih
  let c := (u+1)*v
  have hc : 1 ≤ c := Nat.mul_pos (Nat.succ_pos _) hv
  refine ⟨c,hc,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := hs L hL
  obtain ⟨Q,hQ⟩ := ht (L^(u+1)) (hL.trans (Nat.le_self_pow (by omega) _))
  refine ⟨max P Q,?_⟩
  intro n p _ hp hn hnl A q he hl
  obtain ⟨S,hS,h₀,h₁⟩ := hP ((le_max_left _ _).trans hp) hn hnl A q he hl
  obtain ⟨f,hf,hm⟩ := hQ ((le_max_right _ _).trans hp)
    (hn.trans (Nat.le_mul_of_pos_left n hu)) (product_budget hnl hL u) S q h₀
    (layered_increase h₁ (Nat.pow_le_pow_right (by omega) (Nat.le_succ u)))
  refine ⟨f,by unfold c; rw [pow_mul]; exact hf,?_⟩
  have ha : v*(u*n) ≤ c*n := by
    rw [← mul_assoc,mul_comm v u];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact (eps_le ha).trans (hm.trans
    (Cube.pr_mono fun x hx => ⟨hS _ hx.1,hx.2⟩))

end Recovery

end Cyclic.Orders.Agreement
end
