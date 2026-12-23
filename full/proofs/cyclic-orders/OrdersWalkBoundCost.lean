import OrdersWalkBoundSum

/-! Using the same old list throughout the walk, the
absolute logarithmic cost is bounded by a constant times n⁴
when the input list has cubic rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Denom.Exact (IBox)
open Spread (Cost)
open Ordered (Idx D D_zero D_succ)

def bill := 10004 + (side+4)*(factor₀+1)

theorem price (hn : 1 ≤ n) (hd : d ≤ n^3) (ht : t ≤ factor₀*n^2 + d) :
    (2*n+side*n+2)*t ≤ bill*n^4 := by
  have ha : 2*n+side*n+2 ≤ (side+4)*n := by rw [add_mul];omega
  have h₁ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hb : t ≤ (factor₀+1)*n^3 := by
    rw [add_mul,one_mul]
    exact ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) hd)
  apply (Nat.mul_le_mul ha hb).trans
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (n^4)
    (show (side+4)*(factor₀+1) ≤ bill from Nat.le_add_left _ _))

theorem tags_mono (hn : 1 ≤ n) : 10001*n+1+n+n ≤ bill*n := by
  have h : 10004 ≤ bill := Nat.le_add_right _ _
  exact le_trans (by omega : 10001*n+1+n+n ≤ 10004*n) (Nat.mul_le_mul_right _ h)

lemma row {H : Type} (g : Idx s → ℝ) (i : H → Idx s) :
    D 1 s (fun z : Fin 1 → H => g (i (z 0))) := by
  apply D_succ.mpr
  refine ⟨fun j _ => g j,?_⟩
  intro t
  refine ⟨i t,D_zero.mpr ?_⟩
  simp only [Ordered.slice,Pi.sub_apply,Fin.cons_zero,sub_self]

#print axioms price
#print axioms row
end Cyclic.Orders.Joint.Walks
end
