import OrdersCapacityDirections

/-! The other readouts vanish on a pure word. The difference
witnesses need not be supported on disjoint alphabets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}
variable {J : Type} [Fintype J] {m : J → ℕ}

def pure (L : ∀ j, E →+ (Fin (m j) → ℚ)) (i : J) (v : E) :=
  ∀ j, j ≠ i → L j v = 0

variable {x : I → E} {y : ∀ j, I → Coeff (m j)}
    {L : ∀ j, E →+ (Fin (m j) → ℚ)}
    (A : ∀ j, Supply x (y j) (L j) (pure L j) p B H)
    {r : J → ℕ} (b : ∀ j, Fin (r j) → I)

abbrev Drawing := ∀ j, (A j).Choice (b j)

def assemble (z : Drawing A b) := ∑ j, (A j).total (b j) (z j)

theorem single (z : Drawing A b) (i : J) :
    L i (eval x (assemble A b z)) = L i (eval x ((A i).total (b i) (z i))) := by
  rw [assemble,eval_sum,map_sum,sum_eq_single i]
  · intro j _ hj
    rw [Supply.total,eval_sum,map_sum]
    exact sum_eq_zero fun k _ => (A j).pure (b j k) (z j k) i (Ne.symm hj)
  simp

theorem total_injective (hb : ∀ j, LinearIndependent ℚ (liftRow ∘ y j ∘ b j)) :
    Function.Injective (fun z => eval x (assemble A b z)) := by
  intro z w he
  funext j
  apply (A j).injective _ (hb j)
  exact (single A b z j).symm.trans ((congrArg (L j) he).trans (single A b w j))

theorem drawing_size :
    p^(∑ j, r j) ≤ B^(∑ j, r j) * Fintype.card (Drawing A b) := by
  have h := prod_le_prod' (s:=univ) (fun j _ => (A j).size (b j))
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum] at h
  simpa only [Drawing,Fintype.card_pi] using h

#print axioms total_injective
#print axioms drawing_size
end Cyclic.Orders.Joint.Capacity
end
