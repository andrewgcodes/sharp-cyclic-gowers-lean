import OrdersCapacityFibre

/-! A true clock readout on the entire ambient group, with
no bound on the integral coefficients of the row. -/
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
variable {m k l : ℕ} {d : Fin 3 → ℕ}
    {x : Fin 3 → I → ZMod p} {ok : Fin 3 → I → Prop} {y : ∀ j, I → Coeff (d j)}
    (A : Chart.Data n K C Z)

def contraction (a : Row r) (j : Fin 3) :
    ((i : Fin 3) → Block r (d i)) →+ (Fin (d j) → ℚ) where
  toFun f := fun i => ∑ t, (a t:ℚ) * ((f j t i):ℚ)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add,sum_add_distrib]

def readout (j : Fin 3) : ((i : Fin 3) → Block r (d i)) →+ (Fin (d j) → ℚ) :=
  contraction (clockRow A 0) j

def stamp (a : ZMod p) : ℚ :=
  ((∑ t, clockRow A 0 t * coordinate A a True t : ℤ):ℚ)

theorem stamp_injective (h : ∃ i, A.χ i = 1) : Function.Injective (stamp A) := by
  intro a b he
  unfold stamp at he
  have hh := Int.cast_injective (α:=ℚ) he
  have e := congrArg (Int.cast : ℤ → ZMod p) hh
  simpa only [tick A h,sub_zero] using e

omit [Fintype I] in
theorem reads (j : Fin 3) (i : I) (h : ok j i) :
    readout A j (tupleTerms A x ok y i) = stamp A (x j i) • liftRow (y j i) := by
  funext t
  change (∑ r, (clockRow A 0 r:ℚ) *
    (↑(coordinate A (x j i) (ok j i) r • y j i t):ℚ)) = stamp A (x j i) * (y j i t:ℚ)
  rw [show ok j i = True from propext (iff_true_intro h)]
  simp only [stamp,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id,sum_mul,mul_assoc]


omit [Fintype I] in
theorem read_zero (j : Fin 3) (i : I) (h : y j i = 0) :
    readout A j (tupleTerms A x ok y i) = 0 := by
  ext t
  simp [readout,contraction,tupleTerms,vectorTerms,Activation.outer,h]

#print axioms stamp_injective
#print axioms reads
end Cyclic.Orders.Joint.Capacity
end
