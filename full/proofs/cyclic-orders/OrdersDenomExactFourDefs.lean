import OrdersNearFourDefs

/-! Interfaces for the reduction from near-linear to linearly many
fractional positions. The real coefficients carry no height restriction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

variable {p r s d e r' : ℕ}

def Refined (n : ℕ) (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ) (W : Fin e → ℝ)
    (P : BiAffine r s) (Q : Fin d → BiAffine r s) : Prop :=
  ∀ a x, D (a,x) → ∃ (v : Vec d) (w : Fin e → ℤ),
    (∀ i, |v i| ≤ (2:ℝ)^n) ∧
    (∀ i, ∃ m : ℤ, v i - (Q i).eval (Z a) (Y x) = m) ∧
    (∀ i, (w i).natAbs ≤ 2^n) ∧
    q a x = P.eval (Z a) (Y x) + (∑ i, U i * v i) + ∑ i, W i * (w i:ℝ)

def Refine : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ),
      eps (A*t^8) ≤ pr D → Separate D q →
    ∀ {r s d : ℕ} (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
      (P : BiAffine r s) (Q : Fin d → BiAffine r s),
      Lifts (A*t^8) Z → Lifts (A*t^8) Y → d ≤ A*t^9 → Represents (A*t^8) D q Z Y U P Q →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^8) ≤ pr S ∧
      ∃ r s d e : ℕ, ∃ (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
        (W : Fin e → ℝ) (P : BiAffine r s) (Q : Fin d → BiAffine r s),
        Lifts (C*t^8) Z ∧ Lifts (C*t^8) Y ∧ d ≤ C*t^8 ∧ e ≤ C*t^10 ∧
        Refined (C*t^8) S q Z Y U W P Q

def Extends (Z : ZMod p → Vec r) (Z' : ZMod p → Vec r') :=
  ∃ π : Vec r' →ₗ[ℝ] Vec r, ∀ x, π (Z' x) = Z x

def LineRank (L : ℕ) (S : ZMod p → Prop) (g : ZMod p → Vec d) :=
  ∃ r ≤ L, ∃ (U : Vec r →ₗ[ℝ] Vec d) (c : Vec d), ∀ x, S x → ∃ z, g x = c + U z

structure Normal (A t : ℕ) [NeZero p] (D : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s)
    (f : ZMod p → ZMod p → Vec d) : Prop where
  density : eps (A*t^8) ≤ pr D
  left : Lifts (A*t^8) Z
  right : Lifts (A*t^8) Y
  size : d ≤ A*t^9
  bound : ∀ a x, D (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^9)
  congr : ∀ a x, D (a,x) → ∀ i, ∃ m : ℤ, f a x i - (Q i).eval (Z a) (Y x) = m
  rows : ∀ a, LineRank (A*t^8) (fun x => D (a,x)) (f a)
  cols : ∀ x, LineRank (A*t^8) (fun a => D (a,x)) (fun a => f a x)
  freimanZ : Freiman (fun a => ∃ x, D (a,x)) Z
  freimanY : Freiman (fun x => ∃ a, D (a,x)) Y

def Resolved (A t : ℕ) (S : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d) :=
  ∃ (q : ℕ) (T : Finset (Fin d → ℤ)), 1 ≤ q ∧ q ≤ 2^(A*t^8) ∧
    2^(t^9*d) ≤ 2^(A*t^17)*T.card ∧ (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^9+1)) ∧
    ∀ v ∈ T, ∃ P : BiAffine r s, ∀ a x, S (a,x) → ∃ z : ℤ, z.natAbs ≤ 2^(A*t^9) ∧
      (q:ℝ)*(∑ i, (v i:ℝ) * f a x i) = P.eval (Z a) (Y x) + z

def Resolve : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
      Normal A t D Z Y Q f →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^8) ≤ pr S ∧
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^8) Z' ∧ Lifts (C*t^8) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Resolved C t S Z' Y' f

def Finish : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p r s d : ℕ} (S : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
      d ≤ A*t^9 → (∀ a x, S (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^9)) →
      (∀ a x, S (a,x) → ∀ i, ∃ z : ℤ, f a x i - (Q i).eval (Z a) (Y x) = z) →
      Resolved A t S Z Y f → ∀ U : Vec d, ∃ m l : ℕ, ∃ (U' : Vec m) (W : Vec l)
        (P : BiAffine r s) (Q' : Fin m → BiAffine r s),
        m ≤ C*t^8 ∧ l ≤ C*t^10 ∧
        Refined (C*t^8) S (fun a x => ∑ i, U i*f a x i) Z Y U' W P Q'

end Cyclic.Orders.NearFour.Exact
end
