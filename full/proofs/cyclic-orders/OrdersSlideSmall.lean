import OrdersGateCorrect
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! All genuine lifts of small size, using only the original
integer coordinates. The small multiple of a real readout is
itself such a lift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

def Small (A : I → Z m) (s : ℕ) : Set (I → ℝ) :=
  {f | (∀ i, |f i| ≤ 3*eps s) ∧ ∃ L : Z m →+ ℝ, ∀ i, quotient (f i) = quotient (L (A i))}

def space (A : I → Z m) (s : ℕ) := Submodule.span ℝ (Small A s)

omit [Fintype I] in
theorem difference (f u v : I → ℝ) (L M : Z m →+ ℝ)
    (hf : ∀ i, |f i| ≤ eps s) (hu : ∀ i, |u i| ≤ eps s) (hv : ∀ i, |v i| ≤ eps s)
    (h : ∀ i, quotient (f i + u i - v i) = quotient (L (A i)) - quotient (M (A i))) :
    f + u - v ∈ space A s := by
  refine Submodule.subset_span ⟨fun i => ?_,L-M,fun i => ?_⟩
  · rw [Pi.sub_apply,Pi.add_apply]
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (hf i) (hu i)))
      (hv i)).trans_eq (by ring))
  rw [Pi.sub_apply,Pi.add_apply,AddMonoidHom.sub_apply,h,map_sub]

lemma eval_scaled (F : I → ℝ) (a : ℝ) (w : I → ℤ) :
    eval (a • F) w = a * eval F w := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms difference
end Cyclic.Orders.Joint.Slide
end
