import OrdersCommonDefs
import OrdersMomentsAgreementDefs

/-! The two common-list induction interfaces. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Sharp (eps)

def CommonFaces (e k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ {U : Finset (Domain p a b → ℝ)}, Dict e L U → ∀ g : Domain p a b → ℝ,
    Cube.pr (fun c : Params k (Domain p a b) => ¬Good e L U g c) ≤ η →
    ∃ d, ∃ (F v : Fin d → Domain p a b → ℝ)
      (w : Fin d → Params k (Domain p a b) → Word k → ℤ), TopData k e (L^C) F v w ∧
      ∃ J, Dict (e-1) (L^C) J ∧ Cube.pr (fun c : Params k (Domain p a b) =>
        ¬((∀ j, Star e (w j c) (v j) c) ∧
          N (e-1) (L^C) J (points c) (alt (fun t => g (slot t c)) - topValue F w c))) ≤ C*η

def CommonDirect (e k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ {U : Finset (Domain p a b → ℝ)}, Dict e L U → ∀ g : Domain p a b → ℝ,
    Cube.pr (fun c : Params k (Domain p a b) => ¬Good e L U g c) ≤ η →
    ∃ F, Dict e (L^C) F ∧ ∃ E : Domain p a b → ℝ, (∀ x, N e (L^C) F {x} (E x)) ∧
      ∃ J, Dict (e-1) (L^C) J ∧ Cube.pr (fun c : Params k (Domain p a b) =>
        ¬Good (e-1) (L^C) J (g-E) c) ≤ C*η

end Cyclic.Orders.Agreement
end
