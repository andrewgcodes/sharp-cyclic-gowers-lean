import OrdersShearProfile

/-! Record each translation and each proper monomial once.
Every vector of real coordinates extends uniquely to a
state by setting the omitted coefficients to zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)


def read (x : State k r) : Slot k r → ℝ
  | .inl a => x.base a.1 a.2
  | .inr a => x.poly a.val

def assign (f : Slot k r → ℝ) : State k r where
  base := fun j i => f (.inl (j,i))
  poly := fun a => if h : 1 ≤ blanks a then f (.inr ⟨a,h⟩) else 0
  valid := by
    intro a ha
    simp only [dif_neg (by omega : ¬ 1 ≤ blanks a)]

theorem read_assign (f : Slot k r → ℝ) (a : Slot k r) : read (assign f) a = f a := by
  cases a with
  | inl a => rfl
  | inr a =>
    change (if h : 1 ≤ blanks a.val then f (.inr ⟨a.val,h⟩) else 0) = _
    rw [dif_pos a.property]

theorem read_ext {x y : State k r} (h : ∀ a, read x a = read y a) : x = y := by
  refine State.ext ?_ (Proper.ext x.valid y.valid (fun a => h (.inr a)))
  funext j i
  exact h (.inl (j,i))

def pack (k r : ℕ) : State k r ≃ Vec (dim k r) where
  toFun x i := read x (order k r i)
  invFun v := assign (fun a => v (key a))
  left_inv x := by
    apply read_ext
    intro a
    change read (assign (fun u => read x (order k r (key u)))) a = read x a
    simp only [read_assign,key,Equiv.apply_symm_apply]
  right_inv v := by
    funext i
    change read (assign (fun u => v (key u))) (order k r i) = v i
    simp only [read_assign,key,Equiv.symm_apply_apply]

lemma pack_key (x : State k r) (a : Slot k r) : pack k r x (key a) = read x a := by
  change read x (order k r (key a)) = _
  rw [key,Equiv.apply_symm_apply]

lemma unpack_key (v : Vec (dim k r)) (a : Slot k r) :
    read ((pack k r).symm v) a = v (key a) :=
  read_assign (fun u => v (key u)) a

#print axioms read_assign
#print axioms read_ext
#print axioms pack_key
#print axioms unpack_key

end Cyclic.Orders.Joint.Shear
end
