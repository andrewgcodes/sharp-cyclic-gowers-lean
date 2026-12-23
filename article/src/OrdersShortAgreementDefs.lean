import OrdersAgreementDefs

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

/-- Integer combinations with total coefficient mass at most n. -/
inductive Span (S : Finset H) : ℕ → H → Prop
  | zero : Span S 0 0
  | atom {x : H} (hx : x ∈ S) : Span S 1 x
  | add {n m : ℕ} {x y : H} (hx : Span S n x) (hy : Span S m y) : Span S (n+m) (x+y)
  | neg {n : ℕ} {x : H} (hx : Span S n x) : Span S n (-x)
  | mono {n m : ℕ} {x : H} (hx : Span S n x) (hn : n ≤ m) : Span S m x

def letters (S : Finset H) := insert 0 (S ∪ S.image Neg.neg)

def forms (S : Finset H) : ℕ → Finset H
  | 0 => {0}
  | n+1 => ((letters S) ×ˢ (forms S n)).image fun p => p.1 + p.2

def generators (e : ℕ) (F : Finset (H → ℝ)) (S : Finset H) : Finset ℝ :=
  (F ×ˢ forms S e).image fun p => p.1 p.2

def Dict (e L : ℕ) (F : Finset (H → ℝ)) : Prop :=
  F.card ≤ L ∧ ∀ f ∈ F, NP e L f

def N (e L : ℕ) (F : Finset (H → ℝ)) (S : Finset H) (z : ℝ) : Prop :=
  Span (generators e F S) (2^L) z

def args (T : Finset (X →+ H)) (x : X) := T.image fun t => t x

def inputs (T : Finset (X →+ H)) (S : Finset H) (q : Params k X) :=
  S ∪ args T q.2 ∪ univ.biUnion (fun i => args T (q.1 i))

def Compression (e : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∀ {H : Type} [AddCommGroup H]
    {F : Finset (H → ℝ)}, Dict e L F →
    ∃ F' ⊇ F, Dict e (L^C) F' ∧ ∀ {S U : Finset H}, (∀ u ∈ U, Span S (2^L) u) →
      ∀ {z : ℝ}, N e L F U z → N e (L^C) F' S z

def Propagation (e k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p a : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {H : Type} [AddCommGroup H] {F : Finset (H → ℝ)}, Dict e L F →
    ∃ F' ⊇ F, Dict e (L^C) F' ∧ ∀ {X : Type} [Fintype X] [AddCommGroup X],
      (∀ x : X, p^a • x = 0) → ∀ (T : Finset (X →+ H)) (S : Finset H),
      T.card ≤ L → S.card ≤ L → ∀ U : X → ℝ,
      (∀ q : Params k X, N e L F (inputs T S q) (alt (fun w => U (slot w q)))) →
      eps L ≤ Cube.pr (fun x => N e L F (S ∪ args T x) (U x)) →
      ∀ x, N e (L^C) F' (S ∪ args T x) (U x)

end Cyclic.Orders.Agreement
end
