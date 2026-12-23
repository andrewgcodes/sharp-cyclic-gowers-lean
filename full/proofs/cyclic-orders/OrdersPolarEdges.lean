import OrdersPolarTable

/-! All appearances of the same edge in the active
cubes give one literal difference of a visible position,
including appearances in different translates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (Freiman Lifts)
variable {V : Type} [AddCommGroup V]
    {a : X p r} {b : Fin (copiesDiag r) → ZMod p} {c : ZMod p}
    {h : X p r} {D : X p r → Prop} {i : Fin r} {Z : ZMod p → V}


def usedAt (D : X p r → Prop) (i : Fin r) (x : ZMod p) :=
  ∃ z, D z ∧ z i = x

def firstCopy (r : ℕ) : Fin (copiesDiag r) :=
  ⟨0,pow_pos (Nat.factorial_pos _) _⟩

def step (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (i : Fin r) (Z : ZMod p → V) (x : ZMod p) :=
  Z (a i + (b (firstCopy r) + c*x)) - Z (a i + b (firstCopy r))

lemma at_node (ha : active D a b c h) (j : Fin (copiesDiag r)) (w : Word r) (i : Fin r) :
    usedAt D i (node a b c h j w i) := ⟨_,ha w j,rfl⟩

lemma same_step (hz : Freiman (usedAt D i) Z) (ha : active D a b c h)
    (j : Fin (copiesDiag r)) {w : Word r} {k : Fin r} (hk : k ∉ w) :
    Z (node a b c h j (insert k w) i) =
      Z (node a b c h j w i) + step a b c i Z (h k) := by
  let j₀ := firstCopy r
  have he : node a b c h j (insert k w) i + node a b c h j₀ ∅ i =
      node a b c h j w i + node a b c h j₀ {k} i := by
    simp only [node,vertex,sum_insert hk,sum_empty,sum_singleton]
    abel
  have hh := hz _ _ _ _ (at_node ha j _ i) (at_node ha j₀ _ i)
    (at_node ha j _ i) (at_node ha j₀ _ i) he
  rw [show node a b c h j₀ ∅ i = a i+b j₀ by simp [node,vertex],
      show node a b c h j₀ {k} i = a i+(b j₀+c*h k) by simp [node,vertex]] at hh
  rw [step,← add_sub_assoc]
  exact eq_sub_of_add_eq hh

theorem vertex_law (hz : Freiman (usedAt D i) Z) (ha : active D a b c h)
    (j : Fin (copiesDiag r)) (w : Word r) :
    Z (node a b c h j w i) = Z (a i + b j) + ∑ k ∈ w, step a b c i Z (h k) := by
  induction w using Finset.induction_on with
  | empty => simp [node,vertex]
  | @insert k w hk ih =>
    rw [same_step hz ha j hk,ih,sum_insert hk]
    abel

#print axioms same_step
#print axioms vertex_law

end Cyclic.Orders.Joint.Polarize
end
