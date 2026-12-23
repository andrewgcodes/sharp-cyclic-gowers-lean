import OrdersLayersNearFourDefs
import OrdersCoordNearFourCandidate
import OrdersFibreNearFourDefs
import OrdersPromoteNearFourDefs

/-! The geometric input uses one common family on each fibre. Its
matching is simultaneous over all sampled clocks and the current one. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {p d : ℕ}

def CandidateAxis [NeZero p] (m : ℕ) (R L : ℝ) (i : Fin (d+1)) (ρ : DistFn p (d+1))
    (ξ : X p d → ZMod p) (U : X p d → Prop) : Prop :=
  1 ≤ R ∧ 1 ≤ L ∧ ∃ F : X p d → Candidate m,
  (∀ a, U a → ∃ j, (F a).y j ≤ R ∧ phi ((F a).α j) = chi (ξ a)) ∧
  ∀ {S : Type} [Fintype S] [Nonempty S] (a a' : X p d) (z : S → ZMod p)
    (y y' : ZMod p) (δ : ℝ), 0 ≤ δ → δ ≤ L⁻¹ →
    ρ (axis i a y) (axis i a' y') ≤ δ →
    (∀ l, ρ (axis i a (z l)) (axis i a' (z l)) ≤ δ) →
    Selector.Matching R (L*δ) (F a).y (F a').y
      (fun j l => phi ((F a).α j) (z l)) (fun j l => phi ((F a').α j) (z l))
      (fun j => phi ((F a).α j) y) (fun j => phi ((F a').α j) y')

def AxisCapture [NeZero p] (b : ℕ) (D : Geometry) (t C : ℕ) (i : Fin (d+1))
    (E : X p d → Prop) (ξ : X p d → ZMod p) : Prop :=
  ∃ (U : X p d → Prop) (ρ : DistFn p (d+1)) (m : ℕ) (R L : ℝ),
    (∀ a, U a → E a) ∧ eps (C*t^b) ≤ Cube.pr U ∧ D t C ρ ∧
    m ≤ C*t^(2*b+1) ∧ L ≤ (2:ℝ)^(C*t^b) ∧ CandidateAxis m R L i ρ ξ U

def DescriptorOne (b : ℕ) (D : Geometry) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (i : Fin 2) (S : ZMod p → Prop) (ξ : X p 1 → ZMod p),
      eps (A*t^b) ≤ Cube.pr S → Freiman S (fun x => ((ξ ![x]).val:ℝ)/p) →
      AxisCapture b D t C i (fun a => S (a 0)) ξ

def DescriptorTwo (b : ℕ) (D : Geometry) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (i : Fin 3) (S : ZMod p × ZMod p → Prop) (ξ : X p 2 → ZMod p),
      eps (A*t^b) ≤ Cube.pr S → Separate S (fun x y => ((ξ ![x,y]).val:ℝ)/p) →
      AxisCapture b D t C i (fun a => S (a 0,a 1)) ξ

def AxisInput (b : ℕ) (D : Geometry) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p d : ℕ} [Fact (Nat.Prime p)], R ≤ p → 1 ≤ d → d ≤ 2 →
    ∀ (i : Fin (d+1)) (f : ZMod p → ℝ), unit f →
    ∀ (E : X p d → Prop) (ξ : X p d → ZMod p), eps (A*t^b) ≤ Cube.pr E →
      (∀ a, E a → eps (A*t^b) ≤ freqMass f a (ξ a)) → AxisCapture b D t C i E ξ

end Cyclic.Orders.NearFour
end
