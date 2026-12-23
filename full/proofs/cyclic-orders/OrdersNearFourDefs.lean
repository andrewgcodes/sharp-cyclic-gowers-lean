import OrdersDefs

/-! Dyadic scales for normalized fourth-order inversion.
At integer granularity b the incoming bit budget is t^b.
Allowing t factors per logarithmic dimension costs t^(b+1). -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

abbrev Vec (r : ℕ) := Fin r → ℝ

def Freiman (A : H → Prop) (q : H → V) : Prop :=
  ∀ x y z w, A x → A y → A z → A w → x+y=z+w → q x + q y = q z + q w

def Separate (A : H × H → Prop) (q : H → H → V) : Prop :=
  (∀ a, Freiman (fun x => A (a,x)) (q a)) ∧
  (∀ x, Freiman (fun a => A (a,x)) (fun a => q a x))

def defect (f : H → V) (u : H × H) := f u.1 + f u.2 - f (u.1+u.2)

def Regular [Fintype H] (n : ℕ) (f : H → V) : Prop :=
  (Cube.values (defect f)).card ≤ 2^n

structure Lifts (n : ℕ) (z : ZMod p → Vec r) : Prop where
  size : r ≤ n
  bound : ∀ x i, |z x i| ≤ (2:ℝ)^n
  character : ∀ i, ∃ a : ZMod p, ∀ x, ∃ u : ℤ, z x i = ((a*x).val:ℝ)/p + u
  regular : ∀ [NeZero p], Regular n z

structure BiAffine (r s : ℕ) where
  const : ℝ
  left : Vec r →ₗ[ℝ] ℝ
  right : Vec s →ₗ[ℝ] ℝ
  bil : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ

def BiAffine.eval (P : BiAffine r s) (z : Vec r) (y : Vec s) : ℝ :=
  P.const + P.left z + P.right y + P.bil z y

def Represents (n : ℕ) (A : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
    (P : BiAffine r s) (Q : Fin d → BiAffine r s) : Prop :=
  ∀ a x, A (a,x) → ∃ e : Vec d, (∀ i, |e i| ≤ (2:ℝ)^n) ∧
    (∀ i, ∃ m : ℤ, e i - (Q i).eval (Z a) (Y x) = m) ∧
      q a x = P.eval (Z a) (Y x) + ∑ i, U i * e i

def Pairs (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ),
      eps (A*t^b) ≤ Cube.pr D → Separate D q →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^b) ≤ Cube.pr S ∧
      ∃ r s d : ℕ, ∃ (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
        (P : BiAffine r s) (Q : Fin d → BiAffine r s),
        Lifts (C*t^b) Z ∧ Lifts (C*t^b) Y ∧ d ≤ C*t^(b+1) ∧
        Represents (C*t^b) S q Z Y U P Q

end Cyclic.Orders.NearFour
end
