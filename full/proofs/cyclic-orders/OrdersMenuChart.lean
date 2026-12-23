import OrdersMenuWords

/-! A plane chart fixes its lifts before any response path is
chosen. Its private menu depends only on the chart and the seed.
Both word lengths are counted before applying the dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec BiAffine Lifts)
variable {p r s d n l : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

structure Plane (p r s d n : ℕ) (A : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V) where
  Z : ZMod p → Vec r
  Y : ZMod p → Vec s
  U : Fin d → V
  P : Response.Form r s V
  Q : Fin d → BiAffine r s
  E : ZMod p → ZMod p → Vec d
  hz : Lifts n Z
  hy : Lifts n Y
  bounded : ∀ a b, A (a,b) → Bounded n (E a b)
  residue : ∀ a b, A (a,b) → ∀ i, ∃ z : ℤ, E a b i - (Q i).eval (Z a) (Y b) = z
  value : ∀ a b, A (a,b) → q a b = P.eval (Z a) (Y b) + ∑ i, E a b i • U i

variable {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

theorem from_chart (h : Response.Chart n l A q) :
    ∃ r s d, d ≤ l ∧ Nonempty (Plane p r s d n A q) := by
  obtain ⟨r,s,d,Z,Y,U,P,Q,I,hZ,hY,hd,_,he,hI⟩ := h
  choose! E hb hr hv using hI
  refine ⟨r,s,d,hd,⟨Z,Y,U,P,Q,E,hZ,hY,hb,hr,?_⟩⟩
  intro a b ha
  rw [he _ _ ha,hv _ _ ha]

lemma aug_le {x : Vec r} (h : Bounded n x) (j) : |aug x j| ≤ (2:ℝ)^n := by
  cases j with
  | none => rw [aug,abs_one];exact one_le_pow₀ (by norm_num)
  | some j => exact h j

namespace Plane
variable {J : Type} [Fintype J] {k : ℕ} (M : Plane p r s d n A q)

def T (z : ZMod p × ZMod p) := tensor (M.Z z.1) (M.Y z.2)

def model (D : ℕ) (cols : Fin l → Index r s → ℝ) :=
  source M.P M.Q M.U D cols

lemma measure (D : ℕ) (cols : Fin l → Index r s → ℝ)
    (f : J → ZMod p × ZMod p) (w : J → ℤ)
    (hw : cost w ≤ 2^k) (h : ∀ j, w j ≠ 0 → A (f j)) :
    ∃ a : Vec d, Bounded (k+2*n) (eval (M.T ∘ f) w) ∧ Bounded (k+2*n) a ∧
      Integral (a - (M.model D cols).Q (eval (M.T ∘ f) w)) ∧
      eval (Function.uncurry q ∘ f) w = (M.model D cols).read (eval (M.T ∘ f) w,a) := by
  refine ⟨eval (Function.uncurry M.E ∘ f) w,
    word (n:=2*n) _ _ _ _ w hw ?_⟩
  intro i hi
  have hx := h i hi
  obtain ⟨hr,hv⟩ := encoded M.P M.Q M.U D cols (M.residue _ _ hx)
  refine ⟨?_,?_,hr,(M.value _ _ hx).trans hv.symm⟩
  · intro j
    rw [Function.comp_apply,T,tensor,abs_mul,two_mul,pow_add]
    exact mul_le_mul (aug_le (M.hz.bound _) _) (aug_le (M.hy.bound _) _) (abs_nonneg _) (by positivity)
  intro j
  exact (M.bounded _ _ hx j).trans (pow_le_pow_right₀ (by norm_num) (by omega))

end Plane

#print axioms from_chart
#print axioms Plane.measure
end Cyclic.Orders.Joint.Menu
end
