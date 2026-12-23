import OrdersAgreementCover
import OrdersMomentsCommonDefs

/-! The exact residual identity is required on the cover, where the
next common-list induction hypothesis will be applied. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
set_option autoImplicit false

def CommonCover (e k a b : ℕ) (h : a ≤ a*(k-1)) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ {F : Finset (Domain p a b → ℝ)}, Dict e L F → ∀ g : Domain p a b → ℝ,
    Cube.pr (fun c : Params k (Domain p a b) => ¬Good e L F g c) ≤ η →
    ∃ Z : Domain p (a*(k-1)) b → ℝ, NP (k-1) (L^C) Z ∧
      ∃ J, Dict (e-1) (L^C) J ∧
      Cube.pr (fun x : Params k (Domain p (a*(k-1)) b) =>
        ¬Good (e-1) (L^C) J (g ∘ project p b h - Z) x) ≤ C*η

end Cyclic.Orders.Agreement
end
