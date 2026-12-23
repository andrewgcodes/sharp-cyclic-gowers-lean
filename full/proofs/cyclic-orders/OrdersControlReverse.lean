import OrdersControlReverseChain
import OrdersRectReverse

/-! Reach the weight of the signed variable choices without modifying
them. The prime bound is independent of the event, the selected model
and the density parameter within the given budget. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j h a b L n d : ℕ}

theorem reverse_stage_range (k j a b : ℕ) (hj : j+2 ≤ k)
    (he : ∀ e, j ≤ e → e+3 ≤ k → Exact e a b) : ReverseRun k j a b := by
  apply reverse_stage_of _ _ _ _ hj
  intro h hl hu
  exact reverse_lower k h j a b hl (he (h-1) (by omega) (by omega))

theorem reverse_stage (k j a b : ℕ) (hj : j+2 ≤ k)
    (he : ∀ e, e+2 ≤ k → Exact e a b) : ReverseRun k j a b :=
  reverse_stage_range k j a b hj (fun e _ h => he e (by omega))

theorem Layered.reverse_stage (k j a b : ℕ) (hj : j+2 ≤ k)
    (he : ∀ e, e+2 ≤ k → Exact e a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → 2 ≤ n → n ≤ L → ∀ {A : Domain p a b → Prop} {q : Domain p a b → ℝ}
        {E : Params k (Domain p a b) → Prop}, Layered k j L A q → eps n ≤ Cube.pr E →
        (∀ c, E c → exactCube A q c) →
        ∃ (f : Domain p a b → ℝ) (T : Domain p a b → Domain p a b → ℝ),
          NP (k-1) L f ∧ Choice j L T ∧ (∀ x, A x → q x = f x + T x x) ∧
          ∃ E', (∀ c, E' c → E c) ∧ eps (C*n) ≤ Cube.pr E' ∧
            ReverseStage k j (L^C) T E' := by
  obtain ⟨C,hc,h⟩ := Agreement.reverse_stage k j a b hj he
  refine ⟨C,hc,fun L hL => ?_⟩
  obtain ⟨P,hP⟩ := h L hL
  refine ⟨P,?_⟩
  intro n p _ hp hn hnL A q E hq hden hint
  obtain ⟨f,T,hf,hT,heq⟩ := hq
  refine ⟨f,T,hf,hT,heq,hP hp hn hnL hf hT hden (fun c hc => ?_)⟩
  obtain ⟨hi,ha⟩ := hint c hc
  exact (congrArg alt (funext fun w => (heq (slot w c) (hi w)).symm)).trans ha

#print axioms reverse_stage
#print axioms Layered.reverse_stage
end Cyclic.Orders.Agreement
end
