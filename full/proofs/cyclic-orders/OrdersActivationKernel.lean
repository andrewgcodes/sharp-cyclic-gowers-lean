import OrdersActivationSymbol

/-! A coordinate presentation for one role. In particular,
zero-output letters require no equation identifying the integer
clock with an actual numerical label. -/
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
open Cyclic.Orders.Joint.Activation (ListData)
open Denom.Exact (ev)
namespace Symbol
variable {Y : Z.Anchored k A J K t b}

structure Presentation (s : I → Y.Symbol) (u : I → ℤ) (i : Fin 3) where
  width : ℕ
  short : ListData (fun e : Y.LetterAt i => e.value) H width
  z : I → Fin short.d → ℤ
  c : ℕ
  mult : 1 ≤ c
  small : c < p
  budget : ∀ j, 2^H * cost (z j) + c ≤ 2^(A*t^b)
  input : ∀ j, c • (s j).evalValue i = ev short.U (z j)
  v : I → ℤ
  tick : ∀ j, (s j).a i ≠ none → (v j:ZMod p) = (s j).y i - Board.label i Y.a
  constant : eval z u = 0
  weighted : eval z (fun j => u j * v j) = 0

theorem Presentation.zero {s : I → Y.Symbol} {u : I → ℤ} {i : Fin 3}
    (P : Presentation s u i) :
    eval (fun j => (s j).evalValue i) u = 0 ∧
    eval (fun j => (s j).evalClock i) u ∈ Y.group i :=
  Y.mixed i P.short (fun j => (s j).a i) P.z P.c P.mult P.small P.budget
    P.input u P.v (fun j => (s j).y i) P.tick P.constant P.weighted

def discrepancy (Y : Z.Anchored k A J K t b) (d : ℕ) (y : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Y.Symbol) (u : I → ℤ),
    cost u ≤ 2^d ∧ (∀ i, Nonempty (Presentation s u i)) ∧
    y = eval (fun j => (s j).out) u

theorem in_groups {y : ℝ} (h : discrepancy Y d y) (hd : d ≤ g) :
    ∃ f : Fin 3 → Space Z.chosen.U Y.W, (∀ i, f i ∈ Y.group i) ∧
      Close (step Z.chosen.U Y.W) (radiusCost d g H)
        (real Z.chosen.U Y.W y - (f 0+f 1+f 2)) := by
  obtain ⟨I,_,s,u,hu,hp,rfl⟩ := h
  let P := fun i => Classical.choice (hp i)
  exact ⟨fun i => eval (fun j => (s j).evalClock i) u,fun i => (P i).zero.2,
    saved s u hu hd (fun i => (P i).zero.1)⟩

#print axioms in_groups
end Symbol
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
