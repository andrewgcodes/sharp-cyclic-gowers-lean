import OrdersCornerWordCombine

/-! At a fixed arity, one constant works for every finite
domain group, all targets and all lists of generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



def fee (s : ℕ) := cost (coeff s)

theorem diagonal_near {π : E →+ V} {P : Fin d → V} (f : Nodes s → V)
    (h : ∀ t, Near π P n m (test f t)) :
    Near π P (fee s+n) (fee s+m) (diagonal f) := by
  rw [expression]
  exact combine h Nat.lt_two_pow_self.le

variable {G : Fin s → Type} [∀ i, AddCommGroup (G i)]

def Good (π : E →+ V) (P : Fin d → V) (n m : ℕ) (A : Product G → Prop)
    (f : Product G → V) :=
  ∀ (i : Fin s) (x y z w : Product G), A x → A y → A z → A w →
    (∀ j, j ≠ i → x j = y j ∧ y j = z j ∧ z j = w j) → x i + y i = z i + w i →
    Near π P n m (f x + f y - (f z+f w))

lemma on_grid {π : E →+ V} {P : Fin d → V} {A : Product G → Prop}
    {f : Product G → V} (h : Good π P n m A f)
    (a : Params (s+1) (Product G)) (ha : ∀ w, A (grid a w)) (t : Lines s) :
    Near π P n m (test (fun v => f (grid a v)) t) := by
  obtain ⟨⟨b,i,w,j⟩,hj⟩ := t
  change j ∉ w at hj
  apply h i _ _ _ _ (ha _) (ha _) (ha _) (ha _)
  · intro l hl
    simp only [grid,Function.update_of_ne hl,and_self]
  simp only [grid,Function.update_self,sum_insert hj,sum_empty,sum_singleton]
  abel

theorem transfer [∀ i, Fintype (G i)]
    {π : E →+ V} {P : Fin d → V} {A : Product G → Prop}
    {f : Product G → V} (h : Good π P n m A f) :
    (pr A)^(2^((s+1)*s)) ≤
      pr (fun a : Params (s+1) (Product G) => inside A a ∧
        Near π P (fee s+n) (fee s+m) (alt (fun w => f (slot w a)))) := by
  apply (Coefficients.Grid.mass (k:=s+1) A).trans
  refine Cube.pr_mono fun a ha => ⟨fun w => ?_,?_⟩
  · rw [Coefficients.Grid.slot_eq];exact ha _
  simp only [Coefficients.Grid.slot_eq]
  exact diagonal_near _ (on_grid h a ha)

#print axioms diagonal_near
#print axioms transfer
end Cyclic.Orders.Joint.Corners
end
