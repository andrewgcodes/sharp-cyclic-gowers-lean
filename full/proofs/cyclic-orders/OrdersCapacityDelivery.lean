import OrdersCapacityColumn

/-! One universal finite set controls every determining
column of a signed sum of mixed inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}
open Activation (outer)
variable (A : Chart.Data n K C Z) {d m l : ℕ}

abbrev Block (r d : ℕ) := Fin ((1+r)+r) → Coeff d

def column (M : Block r d) (i : Fin d) : Row r := fun j => M j i

def vectorTerms (x : I → ZMod p) (ok : I → Prop) (y : I → Coeff d) (a : I) :=
  outer (coordinate A (x a) (ok a)) (y a)

theorem column_sum (x : I → ZMod p) (ok : I → Prop) (y : I → Coeff d)
    (w : I → ℤ) (i : Fin d) :
    column (eval (vectorTerms A x ok y) w) i =
      eval (fun a => coordinate A (x a) (ok a)) (fun a => w a*y a i) := by
  funext j
  simp only [column,eval,Finset.sum_apply,Pi.smul_apply,vectorTerms,outer]
  simp only [zsmul_eq_mul,Int.cast_id]
  exact sum_congr rfl fun _ _ => by ring

lemma column_cost (y : I → Coeff d) (w : I → ℤ) (i : Fin d)
    (hy : ∀ a, (y a i).natAbs ≤ 2^m) (hw : cost w ≤ 2^H) :
    cost (fun a => w a*y a i) ≤ 2^(H+m) := by
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hw)
  rw [cost,cost,sum_mul]
  exact sum_le_sum fun a _ => by rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ (hy a)

theorem column_range (hz : Lifts n Z) (hc : C^9 ≤ 2^l)
    (x : I → ZMod p) (ok : I → Prop) (y : I → Coeff d)
    (w : I → ℤ) (hy : ∀ a i, (y a i).natAbs ≤ 2^m) (hw : cost w ≤ 2^H) (i : Fin d) :
    column (eval (vectorTerms A x ok y) w) i ∈ columnSet A (H+m) l := by
  rw [column_sum]
  exact column_mem A hz hc x ok _ (column_cost y w i (fun a => hy a i) hw)

#print axioms column_range
end Cyclic.Orders.Joint.Capacity
end
