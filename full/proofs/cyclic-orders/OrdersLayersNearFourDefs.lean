import OrdersNearFourDefs
import OrdersFibreGlue

/-! One sampled progression for each axis. A node compares its current
position and all its sampled positions. Only the latter are inputs to
its children. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {p k : ℕ}

structure Frame (p k : ℕ) where
  i : Fin k
  ρ : DistFn p k
  T : ℕ
  c : ZMod p
  v : ZMod p

def replace (a : Frame p k) (l : Fin a.T) (x : X p k) :=
  Function.update x a.i (a.c + l.val*a.v)

def near (δ : ℝ) : List (Frame p k) → X p k → X p k → Prop
  | [], _, _ => True
  | a::q, x, y => a.ρ x y ≤ δ ∧ ∀ l : Fin a.T,
      a.ρ (replace a l x) (replace a l y) ≤ δ ∧ near δ q (replace a l x) (replace a l y)

def arrays (D : DistFn p k → Prop) (M : ℕ) (L : ℝ) (g : X p k → ℝ) :=
  ∃ q : List (Frame p k), q.length = k ∧ (∀ a ∈ q, D a.ρ ∧ 0 < a.T ∧ a.T ≤ M) ∧
    ∀ x y δ, 0 ≤ δ → near δ q x y → |g x - g y| ≤ L*δ

abbrev Geometry := ∀ (_t _C : ℕ) {p k : ℕ}, DistFn p k → Prop

def MonotoneGeometry (D : Geometry) : Prop :=
  ∀ {t C C' p k : ℕ} {ρ : DistFn p k}, D t C ρ → C ≤ C' → D t C' ρ

def Glued (b : ℕ) (D : Geometry) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p d : ℕ} [Fact (Nat.Prime p)], R ≤ p → 1 ≤ d → d ≤ 2 →
    ∀ f : ZMod p → ℝ, unit f → eps (A*t^b) ≤ energy (S (d := d+1) f) →
      ∃ g : X p (d+1) → ℝ, unit g ∧ arrays (D t C) (2^(C*t^(2*b+1)))
        ((2:ℝ)^(C*t^b)) g ∧ eps (C*t^b) ≤ ip (S f) g

namespace Sweep

def Stable (a : Frame p k) (L : ℝ) (g h : X p k → ℝ) : Prop :=
  ∀ x y δ ε, 0 ≤ δ → 0 ≤ ε → a.ρ x y ≤ δ →
    (∀ l, a.ρ (replace a l x) (replace a l y) ≤ δ) →
    (∀ l, |g (replace a l x) - g (replace a l y)| ≤ ε) → |h x - h y| ≤ L*(δ+ε)

def Advance (b : ℕ) (D : Geometry) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p d : ℕ} [Fact (Nat.Prime p)], R ≤ p → 1 ≤ d → d ≤ 2 →
    ∀ (f : ZMod p → ℝ) (g : X p (d+1) → ℝ), unit f → unit g → eps (A*t^b) ≤ ip (S f) g →
    ∀ i : Fin (d+1), ∃ (a : Frame p (d+1)) (h : X p (d+1) → ℝ),
      a.i = i ∧ D t C a.ρ ∧ 0 < a.T ∧ a.T ≤ 2^(C*t^(2*b+1)) ∧ unit h ∧
        Stable a ((2:ℝ)^(C*t^b)) g h ∧ eps (C*t^b) ≤ ip (S f) h

end Sweep
end Cyclic.Orders.NearFour
end
