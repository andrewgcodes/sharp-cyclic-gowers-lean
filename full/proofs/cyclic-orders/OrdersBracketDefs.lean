import OrdersShortBCH
import OrdersCoordLayer

/-! Rational rank certificates. Each summand belongs to one arity.
Only the first arity-many linear factors of the summand are used. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {H : Model e}

/-- Right-nested word, with the empty word assigned zero. -/
def rightWord (G : Model d) : List (VecQ d) → VecQ d
  | [] => 0
  | x :: xs => if xs = [] then x else G.bracketQ x (G.rightWord xs)

@[simp] theorem rightWord_singleton (G : Model d) (x : VecQ d) :
    G.rightWord [x] = x := by simp [rightWord]

theorem rightWord_cons (G : Model d) (x : VecQ d) {xs : List (VecQ d)} (hx : xs ≠ []) :
    G.rightWord (x :: xs) = G.bracketQ x (G.rightWord xs) := by
  rw [rightWord, if_neg hx]

theorem rightWord_map (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (xs : List (VecQ d)) : H.rightWord (xs.map f) = f (G.rightWord xs) := by
  induction xs with
  | nil => simp [rightWord]
  | cons x xs ih =>
    by_cases hx : xs = []
    · simp [hx]
    rw [List.map_cons, rightWord_cons H _ (by simpa using hx), ih,
      rightWord_cons G _ hx, hf]

namespace Tensor
abbrev Factors (d : ℕ) := ℕ → VecQ d →ₗ[ℚ] ℚ

def eval (u : Factors d) (xs : List (VecQ d)) : ℚ :=
  ∏ i : Fin xs.length, u i.val (xs.get i)

theorem eval_nil (u : Factors d) : eval u [] = 1 := by
  simp only [eval,List.length_nil,Fin.prod_univ_zero]

theorem eval_cons (u : Factors d) (x : VecQ d) (xs : List (VecQ d)) :
    eval u (x :: xs) = u 0 x * eval (fun i => u (i+1)) xs := by
  unfold eval
  exact Fin.prod_univ_succ _

theorem eval_map (u : Factors e) (f : VecQ d →ₗ[ℚ] VecQ e) (xs : List (VecQ d)) :
    eval u (xs.map f) = eval (fun i => (u i).comp f) xs := by
  induction xs generalizing u with
  | nil => rw [List.map_nil,eval_nil,eval_nil]
  | cons x xs ih => rw [List.map_cons,eval_cons,eval_cons,ih]; rfl

def coeff (r : ℕ) (u : Factors d) (xs : List (VecQ d)) :=
  if xs.length = r then eval u xs else 0

theorem coeff_map (r : ℕ) (u : Factors e) (f : VecQ d →ₗ[ℚ] VecQ e) (xs : List (VecQ d)) :
    coeff r u (xs.map f) = coeff r (fun i => (u i).comp f) xs := by
  simp only [coeff,List.length_map,eval_map]

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def Cost (s : ℕ) (F : List (VecQ d) → V) (B : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (u : ι → Factors d) (v : ι → V),
    Fintype.card ι ≤ B ∧ ∀ xs : List (VecQ d), s ≤ xs.length →
      F xs = ∑ i, coeff (r i) (u i) xs • v i

end Tensor

def JointCost (G : Model d) (W : Submodule ℚ (VecQ d)) (B : ℕ) : Prop :=
  Tensor.Cost 1 (fun xs => W.mkQ (G.rightWord xs)) B

def ScalarCost (G : Model d) (b : VecQ d →ₗ[ℚ] ℚ) (B : ℕ) : Prop :=
  Tensor.Cost 2 (fun xs => b (G.rightWord xs)) B

#print axioms rightWord_map
#print axioms Tensor.coeff_map
end Cyclic.Orders.Nil.Model
end
