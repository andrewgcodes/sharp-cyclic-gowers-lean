import OrdersCapacityShort

/-! Bound a single column of a mixed block. Coarse-only
letters contribute to the constant and the last entries.
The fine entries use the zero weight at those letters. -/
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

variable (A : Chart.Data n K C Z)

abbrev Row (r : ℕ) := Fin ((1+r)+r) → ℤ

def pack (c : ℤ) (x y : Coeff r) : Row r :=
  Fin.append (Fin.append (fun _ : Fin 1 => c) x) y

def coordinate (X : ZMod p) (fine : Prop) :=
  pack 1 (if fine then A.fine X else 0) (A.coarse X)

def weights (w : I → ℤ) (ok : I → Prop) (i : I) := if ok i then w i else 0

lemma weights_le (w : I → ℤ) (ok : I → Prop) : cost (weights w ok) ≤ cost w := by
  unfold cost
  exact sum_le_sum fun i _ => by by_cases h : ok i <;> simp [weights,h]

lemma append_sum {l d : ℕ} (f : I → Coeff l) (g : I → Coeff d) (w : I → ℤ) :
    eval (fun i => Fin.append (f i) (g i)) w = Fin.append (eval f w) (eval g w) := by
  funext i
  cases i using Fin.addCases <;> simp [eval,Finset.sum_apply]

theorem coordinate_sum (x : I → ZMod p) (ok : I → Prop) (w : I → ℤ) :
    eval (fun i => coordinate A (x i) (ok i)) w =
      pack (∑ i, w i) (eval (A.fine ∘ x) (weights w ok)) (eval (A.coarse ∘ x) w) := by
  have hf : eval (fun i => if ok i then A.fine (x i) else 0) w =
      eval (A.fine ∘ x) (weights w ok) := by
    exact sum_congr rfl fun i _ => by by_cases h : ok i <;> simp [weights,h]
  have hc : eval (fun _ : I => fun _ : Fin 1 => (1:ℤ)) w =
      fun _ : Fin 1 => ∑ i, w i := by
    funext i
    simp [eval,Finset.sum_apply]
  unfold coordinate pack
  rw [append_sum,append_sum,hf,hc]
  rfl

theorem abs_sum {w : I → ℤ} (hw : cost w ≤ 2^H) : |∑ i, w i| ≤ 2^H := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [Int.abs_eq_natAbs,← Nat.cast_sum]
  exact_mod_cast hw

theorem coarse_mem {l : ℕ} (hc : C^9 ≤ 2^l)
    (x : I → ZMod p) {w : I → ℤ} (hw : cost w ≤ 2^H) :
    eval (A.coarse ∘ x) w ∈ offsets r (H+l) := by
  have h (i j) : |(A.coarse (x i) j : ℝ)| ≤ 2^l := by
    exact_mod_cast (A.parts.large (x i) j).trans (by exact_mod_cast hc : ((C^9:ℕ):ℤ) ≤ 2^l)
  have hu := Menu.eval_bounded (f:=fun i j => (A.coarse (x i) j : ℝ))
    (n:=l) (fun i _ => h i) hw
  apply in_offsets
  intro j
  have hh := hu j
  simp only [eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply] at hh ⊢
  simp only [zsmul_eq_mul] at hh ⊢
  exact_mod_cast hh

#print axioms coordinate_sum
#print axioms coarse_mem
end Cyclic.Orders.Joint.Capacity
end
