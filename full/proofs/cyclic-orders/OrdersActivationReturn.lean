import OrdersActivationScalar

/-! Relate the finite generator theorem to the actual activated
alphabet. Its size depends only on the original hidden width. -/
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

open Cyclic.Orders.Joint.Drift (Space)
open Cyclic.Orders.Joint.Activation (respects ListData)
open Denom.Exact (ev)
namespace Return.Anchored

variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
  {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
  {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)

def clocksMod (i : Fin 3) : AddSubgroup (ZMod p →+ Space Z.chosen.U Y.W) where
  carrier := {P | ∀ v, P v ∈ Y.group i}
  zero_mem' := fun _ => (Y.group i).zero_mem
  add_mem' := fun h₁ h₂ v => (Y.group i).add_mem (h₁ v) (h₂ v)
  neg_mem' := fun h v => (Y.group i).neg_mem (h v)

theorem respects_value (i : Fin 3) :
    respects (fun e : Y.LetterAt i => e.value) (fun e => e.clock)
      (Y.clocksMod i) (A*t^b) := by
  intro I _ e u hu he v
  rw [Probe.evaluate]
  exact Y.relation i e u hu he v

theorem letter_box (i : Fin 3) :
    ∃ (d : ℕ) (_ : d ≤ m) (P : Fin d → Fin Z.board.count → ℝ),
      ∀ e : Y.LetterAt i, IBox (w+2*n) P e.value := by
  have H' (e : Y.LetterAt i) := Z.board.labels_hit i _ _ e.second_label
  have hw : w+2*n = Z.board.b+2*Z.board.n := by rw [Z.words,Z.ordinary]
  have hm := Z.hidden
  rw [hw]
  fin_cases i
  · exact ⟨_,Z.board.refs.row.width.trans_eq hm,Z.board.refs.row.plane.U,
      fun e => Menu.mem_alphabet.mp (H' e)⟩
  · exact ⟨_,Z.board.refs.col.width.trans_eq hm,Z.board.refs.col.plane.U,
      fun e => Menu.mem_alphabet.mp (H' e)⟩
  exact ⟨_,Z.board.refs.last.width.trans_eq hm,Z.board.refs.last.plane.U,
    fun e => Menu.mem_alphabet.mp (H' e)⟩

theorem short_list (i : Fin 3) (hH : 2 ≤ H) {B : ℕ} (hc : w+2*n ≤ B*H)
    (hd : (B+7)*m+1 ≤ (2^H)^3) :
    ∃ d ≤ m, Nonempty (ListData (fun e : Y.LetterAt i => e.value) H ((B+7)*d)) := by
  obtain ⟨d,hd',P,hP⟩ := Y.letter_box i
  exact ⟨d,hd',Activation.presented _ (P:=P) (b:=B) hH
    (fun e => (hP e).mono hc)
    ((Nat.succ_le_succ (Nat.mul_le_mul_left _ hd')).trans hd)⟩

#print axioms respects_value
#print axioms letter_box
#print axioms short_list
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
