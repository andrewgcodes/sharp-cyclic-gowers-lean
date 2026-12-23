import OrdersDefs

/-! Integral coordinates for the even-sum root system. The origin
index is zero. A true sign represents a plus root, false a minus root.
All observations use cosets as sets in a single finite codomain. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {H : Type} [AddCommGroup H]

abbrev Index (d : ℕ) := Fin (d+1)

def sign (w : Word d) : Index d → Bool :=
  Fin.cases true (fun j => decide (j ∈ w))

/-- The integral pullback of e₀+eᵢ. For i=0 this is the base coordinate. -/
def P (i : Index d) (t : H) : Params d H :=
  Fin.cases (motive := fun _ => Params d H) (0,t)
    (fun j => (Pi.single j t,0)) i

def dir (a b : Index d) (s : Bool) (t : H) : Params d H :=
  if s then P a t + P b t - P 0 t else P a t - P b t

lemma P_add (i : Index d) (t u : H) : P i (t+u) = P i t + P i u := by
  cases i using Fin.cases with
  | zero => simp [P]
  | succ j => simp [P,Pi.single_add]

def line (a b : Index d) (s : Bool) : AddSubgroup (Params d H) :=
  (AddMonoidHom.mk' (dir a b s) (by
    intro t u
    cases s <;> simp only [dir,P_add,if_true,Bool.false_eq_true,if_false] <;> abel)).range

/-- Signed-coordinate map. Used as a list of linear forms only. -/
def z (x : Params d H) : Index d → H :=
  Fin.cases (x.2+x.2+∑ i, x.1 i) (fun j => x.1 j)

lemma z_add (x y : Params d H) (i : Index d) : z (x+y) i = z x i + z y i := by
  cases i using Fin.cases with
  | zero =>
    simp only [z,Fin.cases_zero,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
    abel
  | succ j => simp [z]

/-- The kernel of the projection to the coordinates outside the triple. -/
def block (a b c : Index d) : AddSubgroup (Params d H) where
  carrier := {x | ∀ i, i ≠ a → i ≠ b → i ≠ c → z x i = 0}
  zero_mem' := by
    intro i _ _ _
    cases i using Fin.cases <;> simp [z]
  add_mem' := by
    intro x y hx hy i ia ib ic
    rw [z_add,hx i ia ib ic,hy i ia ib ic,add_zero]
  neg_mem' := by
    intro x hx i ia ib ic
    have he := z_add (-x) x i
    rw [neg_add_cancel,hx i ia ib ic,add_zero] at he
    rw [← he]
    cases i using Fin.cases <;> simp [z]

def coset {A : Type} [AddCommGroup A] (K : AddSubgroup A) (x : A) : Set A :=
  {y | x-y ∈ K}

def F (a b : Index d) (s : Bool) : Params d H → Set (Params d H) := coset (line a b s)
def T (a b c : Index d) : Params d H → Set (Params d H) := coset (block a b c)

variable [Fintype H]

def e (ν : Law (Params d H)) (a b : Index d) (s : Bool) :=
  ν.KL (Law.unif _) - divAt ν (Law.unif _) (F a b s)

#print axioms F
#print axioms T
#print axioms e
end Cyclic.Orders.Root
