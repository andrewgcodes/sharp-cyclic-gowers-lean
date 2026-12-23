import OrdersShortAgreementDefs
import OrdersMomentsAgreementDefs

/-! A common list at all vertices, and the exact lower-order
consequence used when comparing two lists. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k : ℕ}

def points (c : Params k H) : Finset H := inputs {AddMonoidHom.id H} ∅ c

def Good (e L : ℕ) (F : Finset (H → ℝ)) (g : H → ℝ) (c : Params k H) : Prop :=
  N e L F (points c) (alt (fun w => g (slot w c)))

def Common (e k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ {F : Finset (Domain p a b → ℝ)}, Dict e L F → ∀ g : Domain p a b → ℝ,
    Cube.pr (fun c : Params k (Domain p a b) => ¬Good e L F g c) ≤ η →
    ∃ f, NP (k-1) (L^C) f ∧ ∃ F', Dict e (L^C) F' ∧
      Cube.pr (fun x => ¬N e (L^C) F' {x} (g x - f x)) ≤ C*η

def Exact (e a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {F : Finset (Domain p a b → ℝ)}, Dict e L F →
    ∀ g : Domain p a b → ℝ, (∀ c : Params (e+1) (Domain p a b), Good e L F g c) →
    ∃ F', Dict e (L^C) F' ∧ ∀ x, N e (L^C) F' {x} (g x)

end Cyclic.Orders.Agreement
end
