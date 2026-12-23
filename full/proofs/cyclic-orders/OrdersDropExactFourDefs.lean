import OrdersNearFourDefs
import DenomExactBox
import U3NetworkFourier
import U3LinkArc

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {p d : ℕ}

def Covered {V : Type} [AddCommGroup V] (k M : ℕ)
    (A : Finset (ZMod p × V)) (P : Fin d → V) : Prop :=
  ∃ T : Finset (ZMod p × V), T.card ≤ M ∧
    ∀ z ∈ A, ∃ t ∈ T, t.1 = z.1 ∧ IBox k P (z.2 - t.2)

def Cover (k : ℕ) (A : Finset (Plane p)) (P : Fin d → ZMod p) : Prop :=
  Covered k (2^k*A.card) (A+A) P ∧ Covered k (2^k*A.card) (A-A) P

structure Noise [NeZero p] (a C n d : ℕ) (A : Finset (Plane p)) (P : Fin d → ZMod p)
    (Z : Law (Plane p)) : Prop where
  one : Z.H ≤ ↑(C*n*d)
  grow : ∀ m : ℕ, 1 ≤ m → (copies (Z.dif Z) m).H ≤ Z.H + d*Real.log (2*(m:ℝ))
  add : ∀ X Y, U3Network.On A X → U3Network.On A Y → ((X.conv Y).conv Z).H ≤
    Real.log (len A) + Z.H + ↑(C*n)
  sub : ∀ X Y, U3Network.On A X → U3Network.On A Y → ((X.dif Y).conv Z).H ≤
    Real.log (len A) + Z.H + ↑(C*n)
  graph : ∀ X, U3Network.On A X → (X.conv Z).H = X.H + Z.H
  sep : ∀ X, U3Network.On A X → (X.conv (Z.dif Z)).H = X.H + (Z.dif Z).H
  phase : ∀ θ ∈ spectrum Z, ∀ i, |((U3.Lifts.dot θ (0,P i)).valMinAbs:ℝ)| ≤
    p/(16*(d+1:ℝ)*2^(a*n))

def Noises : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [NeZero p] {d : ℕ}, d ≤ a*n^2 → ∀ (A : Finset (Plane p)) (P : Fin d → ZMod p),
      A.Nonempty → Set.InjOn Prod.fst (A : Set (Plane p)) → Cover (a*n) A P → ∃ Z, Noise a C n d A P Z

def graph [NeZero p] {V : Type} (D : ZMod p → Prop) (u : ZMod p → V) : Finset (ZMod p × V) :=
  (univ.filter D).image (fun x => (x,u x))

def GraphCover [NeZero p] {V : Type} [AddCommGroup V] (k : ℕ) (D : ZMod p → Prop)
    (u : ZMod p → V) (P : Fin d → V) : Prop :=
  Covered k (p*2^k) (graph D u + graph D u) P ∧ Covered k (p*2^k) (graph D u - graph D u) P

end Cyclic.Orders.NearFour.Exact
end
