import OrdersClockTestWord

/-! Every word annihilating the concatenated integer
array annihilates each block separately. No condition on the relative
positions of the two defect lists is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



lemma split {z : ZMod m → Fin r → ℤ} {v : ZMod m → Fin l → ℤ}
    (h : w.eval (fun x => Fin.append (z x) (v x)) = 0) : w.eval z = 0 ∧ w.eval v = 0 := by
  constructor
  · funext i
    have hh := congrFun h (i.castAdd l)
    rw [Formal.eval_apply] at hh ⊢
    simpa only [Fin.append_left] using! hh
  funext i
  have hh := congrFun h (i.natAdd r)
  rw [Formal.eval_apply] at hh ⊢
  simpa only [Fin.append_right] using! hh

lemma rescale {x : ℝ} (h : IBox n W x) (hq : q ≤ 2^k) (hb : k+n ≤ b) :
    IBox b W (q • x) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact IBox.mono ⟨_,Denom.Exact.scale_bound hv hq,Denom.Exact.ev_scale _ _ _⟩ hb

def Measured (N : ℕ) (W : Vec d) (F : X → ZMod m → ℝ) :=
  ∃ (q r : ℕ) (z : ZMod m → Fin r → ℤ) (u : ZMod m → Idx N),
    1 ≤ q ∧ q ≤ 2^N ∧ Tuple N z ∧
    ∀ (w : Formal (ZMod m)), w.Valid u → w.eval z = 0 →
      ∀ j : ℕ, w.length ≤ 2^j → ∀ i, IBox (j+1+N) W (q • w.eval (F i))

#print axioms split
#print axioms rescale
end Cyclic.Orders.Joint.Digits
end
