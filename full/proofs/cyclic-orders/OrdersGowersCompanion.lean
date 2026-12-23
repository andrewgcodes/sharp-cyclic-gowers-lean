import OrdersGowersCompanionCore
import OrdersRectCompanionDefs
import OrdersPartnersCompanionDefs

/-! Exact labels for both the no-wrap grid and its prime-order
embedding. The proof uses just the additive quadruple property on
the embedded set. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {t m S n k : ℕ}

theorem label_exact (A : H → Prop) (x : H → Fin (t*m) → ℕ)
    (h : ∀ a b c d, A a → A b → A c → A d → a+b=c+d →
      ∀ i, (x a i : ℤ) + x b i = x c i + x d i)
    (c : Params (t+1) H) (hc : inside A c) :
    alt (fun w => label t m (x (slot w c))) = 0 := by
  funext j
  have he := monomial_exact A (fun i y => (x y (finProdFinEquiv (i,block t m j i)) : ℤ))
    (fun i a b z d ha hb hz hd e => h a b z d ha hb hz hd e (finProdFinEquiv (i,block t m j i)))
    c hc (Nat.lt_succ_self t)
  simp only [alt,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
  exact he

theorem grid_exact (A : Finset H) (x : H → Fin (t*m) → ℕ)
    (h : ∀ a b c d, a ∈ A → b ∈ A → c ∈ A → d ∈ A → a+b=c+d →
      ∀ i, (x a i : ℤ) + x b i = x c i + x d i)
    (c : Params (t+1) H) (hc : inside (· ∈ A) c) :
    alt (fun w => label t m (x (slot w c))) = 0 :=
  label_exact (· ∈ A) x h c hc

namespace GridEmbedding

theorem digits_affine (g : GridEmbedding n S H) (c : Params k H)
    (hc : inside g.A c) (w : Word k) :
    (fun i => (g.digits (slot w c) i : ℤ)) =
      Coord.affine (fun i => (g.digits c.2 i : ℤ))
        (fun j i => (g.digits (slot {j} c) i : ℤ) - g.digits c.2 i) w :=
  freiman_slot g.A (fun y i => (g.digits y i : ℤ)) g.quad_A c hc w

theorem exact (g : GridEmbedding (t*m) S H) (c : Params (t+1) H) (hc : inside g.A c) :
    alt (fun w => label t m (g.digits (slot w c))) = 0 :=
  label_exact g.A g.digits g.quad_at c hc

/-- Arbitrary integer coefficients include the positional encoding
used for the scalar example. -/
theorem scalar_exact (g : GridEmbedding (t*m) S H) (a : Fin (m^t) → ℤ)
    (c : Params (t+1) H) (hc : inside g.A c) :
    alt (fun w => ∑ j, a j * label t m (g.digits (slot w c)) j) = 0 := by
  have he (j : Fin (m^t)) := congrFun (g.exact c hc) j
  simp only [alt,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at he
  simp only [zsmul_eq_mul] at he
  simp only [alt,zsmul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm _ (a j)]
  rw [← mul_sum,he j,mul_zero]

end GridEmbedding

#print axioms label_exact
#print axioms grid_exact
#print axioms GridEmbedding.digits_affine
#print axioms GridEmbedding.exact
#print axioms GridEmbedding.scalar_exact
end Cyclic.Orders.Companion
end
