import OrdersRadixCharacterTurn

/-! One scalar frequency per row suffices for an arbitrary
finite list of measurements. The same powers of the radix
serve for every row. Four-term equalities hold exactly. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}
variable {X : Type} [Fintype X]


def Calibrates [NeZero P] (q : X → Fin m → ℝ) (ε : ℝ)
    (β : X → ZMod P) (u : Fin m → ZMod P) :=
  (∀ x y a b, q x + q y = q a + q b → β x + β y = β a + β b) ∧
  ∀ x i, ‖e (q x i) - chi (β x) (u i)‖ ≤ ε

theorem calibrate (q : X → Fin m → ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (P : ℕ) [NeZero P], B^(m+1) ≤ P →
      ∃ β : X → ZMod P, Calibrates q ε β (fun i => (B:ZMod P)^i.val) := by
  obtain ⟨B,hB,H⟩ := preserve_rows q hε
  refine ⟨B,hB,?_⟩
  intro P _ hp
  obtain ⟨a,ha,he⟩ := H P hp
  refine ⟨fun x => (a x:ZMod P),?_,?_⟩
  · intro x y z t h
    rw [← Int.cast_add,← Int.cast_add,ha x y z t h]
  intro x i
  rw [chi_integer]
  exact (he x i).close

omit [Fintype X] in
theorem Calibrates.pull [NeZero P] {Y : Type} {q : X → Fin m → ℝ}
    {β : X → ZMod P} {u : Fin m → ZMod P} (h : Calibrates q ε β u) (f : Y → X) :
    Calibrates (q ∘ f) ε (β ∘ f) u :=
  ⟨fun _ _ _ _ he => h.1 _ _ _ _ he,fun y i => h.2 (f y) i⟩

#print axioms calibrate
#print axioms Calibrates.pull

end Cyclic.Orders.Joint.Radix
end
