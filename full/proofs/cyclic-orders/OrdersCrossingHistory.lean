import OrdersCrossingTracks

/-! Record the numerical choices in chronological order.
To compare two output points one follows their calls in
reverse order. Each call on the two sides uses the same
indices and the same numerical choices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)
variable {T N B k : ℕ} {δ ε : ℝ}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable {R S : X p (r+2) → X p (r+2) → Prop}


abbrev History (p : ℕ) := List (Draw p × ZMod p)
abbrev Calls (m J : ℕ) := Call (filterLength m) (sampleLength m (J+J))

variable [Fact (Nat.Prime p)]

def pullOnce (m J : ℕ) (d : Draw p) (q : ZMod p) (R : X p (r+2) → X p (r+2) → Prop)
    (x y : X p (r+2)) :=
  ∀ a : Calls m J, R (callAt d q a x) (callAt d q a y)

def pullCalls : History p → ℕ → ℕ → (X p (r+2) → X p (r+2) → Prop) →
    X p (r+2) → X p (r+2) → Prop
  | [], _, _, P => P
  | (d,q)::s, m, J, P => pullCalls s (moveCost m) (J+J) (pullOnce m J d q P)

theorem pull_mono (s : History p) (h : ∀ x y, R x y → S x y)
    (hs : pullCalls s m J R v w) : pullCalls s m J S v w := by
  induction s generalizing m J R S with
  | nil => exact h v w hs
  | cons b s ih =>
    obtain ⟨d,q⟩ := b
    rw [pullCalls] at hs ⊢
    exact ih (fun x y he a => h _ _ (he a)) hs

def finalCost : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => finalCost k (moveCost m)

def requiredSize : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, m, J => max (sampleLength m (J+J)) (requiredSize k (moveCost m) (J+J))

def stepFactor (m J : ℕ) : ℕ := 32 * powerSize (16*m+5) (J+J) + 12

def totalFactor : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, m, J => totalFactor k (moveCost m) (J+J) * stepFactor m J

lemma factor_pos (k m J : ℕ) : 0 < totalFactor k m J := by
  induction k generalizing m J with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [totalFactor]
    exact Nat.mul_pos (ih _ _) (by unfold stepFactor; omega)

#print axioms pull_mono
#print axioms factor_pos

end Cyclic.Orders.Joint.Crossing
end
