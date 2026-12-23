import OrdersShearCommutator

/-! Track integral coefficient formulas together with
weighted degree in the two inputs. This allows arbitrary
finite sums of monomial contributions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open ArrayLift (IntForm)
variable {d l : ℕ} {w : Fin d → ℕ} {f g : Vec d → Vec d → ℝ}


def Formula (w : Fin d → ℕ) (n : ℕ) (F : Vec d → Vec d → ℝ) :=
  Cyclic.Sharp.Balance.Word w n F ∧ IntForm F

lemma Formula.zero : Formula w n (fun _ _ => 0) :=
  ⟨Cyclic.Sharp.Balance.Word.zero,by simpa only [Int.cast_zero] using IntForm.const (d:=d) 0⟩

lemma Formula.one : Formula w n (fun _ _ => 1) :=
  ⟨Cyclic.Sharp.Balance.Word.one,by simpa only [Int.cast_one] using IntForm.const (d:=d) 1⟩

lemma Formula.fst (i : Fin d) : Formula w (w i) (fun x _ => x i) :=
  ⟨Cyclic.Sharp.Balance.Word.fst i,IntForm.left i⟩

lemma Formula.snd (i : Fin d) : Formula w (w i) (fun _ y => y i) :=
  ⟨Cyclic.Sharp.Balance.Word.snd i,IntForm.right i⟩

lemma Formula.add (hf : Formula w n f) (hg : Formula w n g) :
    Formula w n (fun x y => f x y + g x y) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma Formula.mul (hf : Formula w n f) (hg : Formula w l g) :
    Formula w (n+l) (fun x y => f x y * g x y) :=
  ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

lemma Formula.sum {I : Type} (s : Finset I) (F : I → Vec d → Vec d → ℝ)
    (h : ∀ i ∈ s, Formula w n (F i)) :
    Formula w n (fun x y => ∑ i ∈ s, F i x y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Formula.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Formula.prod {I : Type} (s : Finset I) (cost : I → ℕ) (F : I → Vec d → Vec d → ℝ)
    (h : ∀ i ∈ s, Formula w (cost i) (F i)) :
    Formula w (∑ i ∈ s, cost i) (fun x y => ∏ i ∈ s, F i x y) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Formula.one
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms Formula.zero
#print axioms Formula.one
#print axioms Formula.fst
#print axioms Formula.snd
#print axioms Formula.add
#print axioms Formula.mul
#print axioms Formula.sum
#print axioms Formula.prod

end Cyclic.Orders.Joint.Shear
end
