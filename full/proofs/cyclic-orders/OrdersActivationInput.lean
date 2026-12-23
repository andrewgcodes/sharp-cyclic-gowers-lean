import OrdersActivationRows

/-! The mixed tensor has one block per role. A formal letter
requires the same constant reading, with no clock condition
at its zero measurement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Activation (ListData outer)
open Denom.Exact (ev)
namespace Symbol
variable {Y : Z.Anchored k A J K t b}

structure Input (s : I → Y.Symbol) (i : Fin 3) where
  width : ℕ
  short : ListData (fun e : Y.LetterAt i => e.value) H width
  z : I → Fin short.d → ℤ
  mult : ℕ
  pos : 1 ≤ mult
  small : mult < p
  budget : ∀ j, 2^H * cost (z j) + mult ≤ 2^(A*t^b)
  input : ∀ j, mult • (s j).evalValue i = ev short.U (z j)
  rows : ℕ
  coord : I → Fin rows → ℤ
  constant : Fin rows
  one : ∀ j, coord j constant = 1
  row : Fin rows → ℤ
  tick : ∀ j, (s j).a i ≠ none →
    ((∑ a, row a*coord j a : ℤ) : ZMod p) = (s j).y i - Board.label i Y.a

def Input.block {s : I → Y.Symbol} {i : Fin 3} (P : Input s i) (j : I) :=
  outer (P.coord j) (P.z j)

theorem Input.present {s : I → Y.Symbol} {i : Fin 3} (P : Input s i)
    (u : I → ℤ) (h : eval P.block u = 0) :
    Nonempty (Presentation s u i) :=
  ⟨⟨P.width,P.short,P.z,P.mult,P.pos,P.small,P.budget,P.input,
    fun j => ∑ a, P.row a * P.coord j a,P.tick,
    Activation.constant _ _ _ h P.constant P.one,Activation.contraction _ _ _ h P.row⟩⟩

def mixedBlock {s : I → Y.Symbol} (P : ∀ i, Input s i) (j : I) (i : Fin 3) :=
  (P i).block j

theorem vanishing {s : I → Y.Symbol} (P : ∀ i, Input s i) (u : I → ℤ)
    (hu : cost u ≤ 2^d) (h : eval (mixedBlock P) u = 0) :
    discrepancy Y d (eval (fun j => (s j).out) u) := by
  refine ⟨I,inferInstance,s,u,hu,fun i => (P i).present u ?_,rfl⟩
  simpa only [eval,Finset.sum_apply,Pi.smul_apply,mixedBlock,Pi.zero_apply] using congrFun h i

#print axioms vanishing
end Symbol
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
