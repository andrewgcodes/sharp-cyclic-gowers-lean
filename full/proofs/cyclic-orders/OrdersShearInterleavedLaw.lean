import OrdersShearCombined
import OrdersApexEmbedProduct

/-! Reading a factor selects coordinates without changing
any coefficient. This transports the integer law even when
the dimensions of the factors differ. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model axis)
open ArrayLift (IntForm IntegerLaw SignedAxes)
variable {ι : Type} [Fintype ι] {d : ι → ℕ} (G : ∀ i, Model (d i))


lemma int_read (i : ι) {f : Vec (d i) → Vec (d i) → ℝ} (hf : IntForm f) :
    IntForm (fun x y => f (Nil.Interleaved.read G x i) (Nil.Interleaved.read G y i)) := by
  induction hf with
  | left a => exact IntForm.left (Nil.Interleaved.key G i a)
  | right a => exact IntForm.right (Nil.Interleaved.key G i a)
  | const c => exact IntForm.const c
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

theorem interleaved_integer (hi : ∀ i, IntegerLaw (G i)) :
    IntegerLaw (Nil.Interleaved.model G) := by
  refine Nil.Interleaved.all_keys G ?_
  intro i j
  change IntForm (fun x y => Nil.Interleaved.read G ((Nil.Interleaved.model G).mul x y) i j)
  simp only [Nil.Interleaved.read_mul]
  exact int_read G i (hi i j)

lemma same_axis (i : ι) (j : Fin (d i)) (t : ℝ) :
    Nil.Interleaved.read G (axis (Nil.Interleaved.key G i j) t) i = axis j t := by
  funext l
  simp [Nil.Interleaved.read,axis,Nil.Interleaved.key]

lemma other_axis {i u : ι} (hu : u ≠ i) (j : Fin (d i)) (t : ℝ) :
    Nil.Interleaved.read G (axis (Nil.Interleaved.key G i j) t) u = 0 := by
  funext l
  change (if Nil.Interleaved.key G u l = Nil.Interleaved.key G i j then t else 0) = 0
  refine if_neg (fun he => hu ?_)
  exact congrArg Sigma.fst ((Nil.Interleaved.order G).symm.injective he)

lemma other_comm {i u : ι} (hu : u ≠ i) (j : Fin (d i)) (t : ℝ)
    (x : Vec (Nil.Interleaved.dim d)) :
    Nil.Interleaved.read G ((Nil.Interleaved.model G).comm (axis (Nil.Interleaved.key G i j) t) x) u =
      0 := by
  rw [Nil.Interleaved.read_comm,other_axis G hu,Model.comm,Model.zero_mul,
    Model.mul_zero,Model.mul_inv]

#print axioms int_read
#print axioms interleaved_integer
#print axioms same_axis
#print axioms other_axis
#print axioms other_comm

end Cyclic.Orders.Joint.Shear
end
