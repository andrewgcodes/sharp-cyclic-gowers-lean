import OrdersRebaseJointEndpoint
import GowersCore

/-! Transport the base and its neighbors by a bijection.
On three supported points require the resulting fourth point
to be correct even when it leaves the support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] {d : ℕ}
variable {φ : I ≃ J} {f : J → ℂ} {x : I} {h : Fin d → I}


def Preserves (φ : I ≃ J) (f : J → ℂ) : Prop :=
  ∀ x y z, f (φ x) ≠ 0 → f (φ y) ≠ 0 → f (φ z) ≠ 0 →
    φ (x+y-z) = φ x + φ y - φ z

def directions (φ : I ≃ J) (x : I) (d : ℕ) : (Fin d → I) ≃ (Fin d → J) where
  toFun h i := φ (x+h i) - φ x
  invFun k i := φ.symm (φ x + k i) - x
  left_inv h := by
    funext i
    change φ.symm (φ x + (φ (x+h i) - φ x)) - x = h i
    rw [show φ x + (φ (x + h i) - φ x) = φ (x+h i) by abel,Equiv.symm_apply_apply]
    abel
  right_inv k := by
    funext i
    change φ (x + (φ.symm (φ x + k i) - x)) - φ x = k i
    rw [show x + (φ.symm (φ x + k i) - x) = φ.symm (φ x + k i) by abel,
      Equiv.apply_symm_apply]
    abel

lemma directions_apply (φ : I ≃ J) (x : I) (h : Fin d → I) (i : Fin d) :
    directions φ x d h i = φ (x+h i) - φ x := rfl

lemma supported {g : I → ℂ} (hc : cube (fun _ => g) h x ≠ 0) (a : Finset (Fin d)) :
    g (vertex h x a) ≠ 0 := by
  intro he
  apply hc
  apply prod_eq_zero (mem_univ a)
  simp [he,twist]

theorem Preserves.vertex_eq (hp : Preserves φ f)
    (hc : cube (fun _ => f ∘ φ) h x ≠ 0 ∨
      cube (fun _ => f) (directions φ x d h) (φ x) ≠ 0) (a : Finset (Fin d)) :
    φ (vertex h x a) = vertex (directions φ x d h) (φ x) a := by
  have hs (u : Finset (Fin d)) (he : φ (vertex h x u) =
      vertex (directions φ x d h) (φ x) u) : f (φ (vertex h x u)) ≠ 0 := by
    rcases hc with h₀|h₀
    · exact supported h₀ u
    rw [he]
    exact supported h₀ u
  have hx : f (φ x) ≠ 0 := by simpa [vertex] using hs ∅ (by simp [vertex])
  induction a using Finset.induction_on with
  | empty => simp [vertex]
  | @insert i a hi ih =>
    have hy : f (φ (x+h i)) ≠ 0 := by
      simpa [vertex] using hs {i} (by simp [vertex,directions_apply])
    have hstep {T : Type} [AddCommGroup T] (k : Fin d → T) (z : T) :
        vertex k z (insert i a) = vertex k z a + (z+k i) - z := by
      rw [vertex,vertex,sum_insert hi]
      abel
    rw [hstep,hstep,hp _ _ _ (hs a ih) hy hx,ih,directions_apply]
    abel

#print axioms directions_apply
#print axioms supported
#print axioms Preserves.vertex_eq

end Cyclic.Orders.Joint.Radix
end
