import OrdersDropDefs

noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Ordered Module
set_option autoImplicit false
variable {H V U : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U] {m r : ℕ}

def Output (t d : ℕ) (T : Tab m r H U) (A : H → Prop) (M : H → U →ₗ[ℚ] V) :=
  ∃ L : V →ₗ[ℚ] V, finrank ℚ (LinearMap.range (LinearMap.id - L)) ≤ 4*d ∧
  ∃ T' : Tab m r H U, B m r t T' ∧ E m r t (T - T') ∧
  ∃ (N N' N'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop),
    (∀ a, S a → A a ∧ E m r t (fun p x z => L (M a (T p x z)) - N a (T' p x z))) ∧
    eps t ≤ Cube.pr (fun y : (Fin m → H) × H × H => S y.2.1 ∧ D r t
      (fun z x => (N y.2.1 + N' y.2.2 + N'' (u-y.2.1-y.2.2)) (T' y.1 x z)))

def Reduction (m r : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {t d : ℕ}, 2 ≤ t → ∀ {H V U Z : Type}
    [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]
    {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V},
    B m r t T → Drop.Controls Z t d T A M → Output (C*t) d T A M

end Cyclic.Orders.Rect
end
