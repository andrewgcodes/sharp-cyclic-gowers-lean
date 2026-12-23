import OrdersOrderedMetricPreserve

/-! A single set of tag representatives acts on both tables. Thus the
discard is a pure tag, and the metric residual is charged only through
a bounded sum, even when the readout has arbitrary coefficients. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {C : Balls V} {F g : Tab m r H V} {d : ℕ} {c : Tab m r H (Fin d → ℚ)}

theorem Table.difference (hF : Table m r n L (C.near n) F) (hg : E m r n g)
    (hc : ∀ p x z, Short.SmallVec (2^L) (c p x z)) (U : (Fin d → ℚ) →ₗ[ℚ] V)
    (h : ∀ p x z, C.near n (F p x z - g p x z - U (c p x z))) :
    ∃ (F' : Tab m r H V) (c' : Tab m r H (Fin d → ℚ)),
      Table m r (diffCost m r*n) (diffCost m r*(L+1)) (C.near (diffCost m r*n)) F' ∧
      (∀ p x z, Short.SmallVec (2^(diffCost m r*(L+1))) (c' p x z)) ∧
      E m r (diffCost m r*n) (F-F') ∧
      ∀ p x z, C.near (diffCost m r*n) (F' p x z - U (c' p x z)) := by
  obtain ⟨a,ha⟩ := Cut.kill hg
  refine ⟨_,_,(Cut.regular a hF).mono le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ L)) (fun _ => id),
    Cut.small a hc,Cut.discard' a F,?_⟩
  have hh := Cut.near a (F := F - g - fun p x z => U (c p x z)) h
  rw [Cut.apply_sub,Cut.apply_sub,ha,sub_zero,← Cut.apply_map a U (fun _ _ => map_sub U _ _)] at hh
  exact hh

end Cyclic.Orders.Coefficients
end
