import OrdersActivationReference

/-! A decomposed letter is either an actual response, with
one term for each relevant coordinate, or a zero-output formal
letter. Their tests will use the same finite group bounds. -/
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

structure Symbol where
  out : ℝ
  a : ∀ i, Option (Y.LetterAt i)
  y : Fin 3 → ZMod p
  present : ∀ i, Y.atPoint i (a i) (y i)
  split : IBox H Z.chosen.U
    (out - (Y.slot 0 (a 0) (y 0) + Y.slot 1 (a 1) (y 1) + Y.slot 2 (a 2) (y 2)))

def formal (y : Fin 3 → ZMod p) : Y.Symbol where
  out := 0
  a _ := none
  y := y
  present _ _ h := by contradiction
  split := by
    simp only [slot,input,fill,Option.elim_none,Z.chosen.zero,add_zero,sub_zero]
    exact IBox.zero _ _

namespace Symbol
variable {Y : Z.Anchored k A J K t b}

def evalValue (s : Y.Symbol) (i : Fin 3) := Y.input i (s.a i)

def evalClock (s : Y.Symbol) (i : Fin 3) :=
  Y.clock i (s.a i) (s.y i - Board.label i Y.a)

def response (s : Y.Symbol) (i : Fin 3) := Y.slot i (s.a i) (s.y i)

lemma combine {G : Type} [AddCommGroup G] (v f g : I → G) (u : I → ℤ) :
    eval (fun z => v z + f z + g z) u = eval v u + eval f u + eval g u := by
  simp only [eval,smul_add,sum_add_distrib]

theorem error_box (s : I → Y.Symbol) (u : I → ℤ) (hu : cost u ≤ 2^d) :
    let R := fun i => eval (fun j => (s j).response i) u
    IBox (d+H) Z.chosen.U (eval (fun j => (s j).out) u - (R 0+R 1+R 2)) := by
  let E := fun j => (s j).out - ((s j).response 0+(s j).response 1+(s j).response 2)
  have h : IBox (d+H) Z.chosen.U (eval E u) := Menu.box_eval u E hu (fun j _ => (s j).split)
  unfold E at h
  rw [Menu.eval_sub,combine] at h
  exact h

def radiusCost (d g H : ℕ) := (2:ℝ)^(d+H) + (charge d g H + charge d g H + charge d g H)

theorem saved (s : I → Y.Symbol) (u : I → ℤ) (hu : cost u ≤ 2^d) (hd : d ≤ g)
    (he : ∀ i, eval (fun j => (s j).evalValue i) u = 0) :
    let P := fun i => eval (fun j => (s j).evalClock i) u
    Close (step Z.chosen.U Y.W) (radiusCost d g H)
      (real Z.chosen.U Y.W (eval (fun j => (s j).out) u) - (P 0+P 1+P 2)) := by
  let P := fun i => eval (fun j => (s j).evalClock i) u
  let R := fun i => eval (fun j => (s j).response i) u
  have hc (i) : Close (step Z.chosen.U Y.W) (charge d g H) (real Z.chosen.U Y.W (R i)-P i) :=
    Y.controlled i (fun j => (s j).a i) (fun j => (s j).y i) u hu hd (he i)
      (fun j => (s j).present i)
  have H₀ := Drift.box_close (error_box s u hu) Y.W
  have h := H₀.add (((hc 0).add (hc 1)).add (hc 2))
  rw [map_sub,map_add,map_add] at h
  convert h using 1
  · rfl
  dsimp only [P,R]
  abel

#print axioms saved
end Symbol
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
