import OrdersWindowLift

/-! Numeric readouts and the generator list are kept
unchanged by the restriction. The codomain can be any additive
group and the allowed discrepancies any predicate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

variable [AddCommGroup V]

def Lines {r : ℕ} (A : Corners.Triple r → Prop) (f : Corners.Triple r → V) (R : V → Prop) :=
  ∀ (i : Fin 3) (x y u v : Corners.Triple r), A x → A y → A u → A v →
    (∀ a, a ≠ i → x a = y a ∧ y a = u a ∧ u a = v a) →
    x i + y i = u i + v i → R (f x + f y - (f u + f v))

omit [Fintype V] [NeZero m] in
theorem pull_lines {A : Mesh m → Prop} {z : Corners.Triple p × Corners.Triple p}
    {D : Corners.Triple p → Prop} {f : Corners.Triple p → V} {R : V → Prop}
    (h : Lines D f R) (ha : ∀ i, A i → D (draw z i)) :
    Lines (image A) (f ∘ act z) R := by
  have hd (x) (hx : image A x) : D (act z x) := by
    obtain ⟨i,hi,rfl⟩ := hx
    rw [act_index]
    exact ha _ hi
  intro i x y u v hx hy hu hv he hq
  apply h i _ _ _ _ (hd _ hx) (hd _ hy) (hd _ hu) (hd _ hv) _
    (preserve z A hx hy hu hv i hq)
  intro a hne
  obtain ⟨h₀,h₁,h₂⟩ := he a hne
  simp only [act,h₀,h₁,h₂,and_self]

#print axioms pull_lines
end Cyclic.Orders.Joint.Window
end
