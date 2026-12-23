import OrdersRadixDirections

/-! Transport the cube product without first classifying
the supported cubes. Nonvanishing on either side forces
agreement on every vertex. This works at every order. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] {d : ℕ}
variable {φ : I ≃ J} {f : J → ℂ} {x : I} {h : Fin d → I}


theorem Preserves.cube_eq (hp : Preserves φ f) (h : Fin d → I) (x : I) :
    cube (fun _ => f ∘ φ) h x = cube (fun _ => f) (directions φ x d h) (φ x) := by
  by_cases hc : cube (fun _ => f ∘ φ) h x ≠ 0 ∨
      cube (fun _ => f) (directions φ x d h) (φ x) ≠ 0
  · apply prod_congr rfl
    intro a _
    exact congrArg (fun t => twist a.card (f t)) (hp.vertex_eq hc a)
  obtain ⟨hl,hr⟩ := not_or.mp hc
  exact (not_ne_iff.mp hl).trans (not_ne_iff.mp hr).symm

variable [Fintype I] [Fintype J]

theorem Preserves.mixed_eq (hp : Preserves φ f) (d : ℕ) :
    mixed (fun _ : Finset (Fin d) => f ∘ φ) = mixed (fun _ : Finset (Fin d) => f) := by
  unfold mixed
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine Fintype.expect_equiv φ _ _ fun x => ?_
  exact Fintype.expect_equiv (directions φ x d) _ _ fun h => hp.cube_eq h x

theorem Preserves.norm_eq (hp : Preserves φ f) (d : ℕ) : U d (f ∘ φ) = U d f := by
  rw [U,U,hp.mixed_eq]

#print axioms Preserves.cube_eq
#print axioms Preserves.mixed_eq
#print axioms Preserves.norm_eq

end Cyclic.Orders.Joint.Radix
end
