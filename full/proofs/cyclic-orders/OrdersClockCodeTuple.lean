import OrdersClockCodeError

/-! All enlarged arrays use integer columns. Both
concatenation and conversion to real coordinates are exact. -/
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



open NearFour.Anchor (realZ)

def Tuple (n : ℕ) (z : ZMod m → Fin r → ℤ) : Prop :=
  r ≤ n ∧ (∀ x i, (z x i).natAbs ≤ 2^n) ∧ Regular n z

theorem Tuple.mono {z : ZMod m → Fin r → ℤ} (h : Tuple n z) (hk : n ≤ k) :
    Tuple k z :=
  ⟨h.1.trans hk,fun x i => (h.2.1 x i).trans (Nat.pow_le_pow_right (by decide) hk),
    (show Small n (defect z) from h.2.2).mono hk⟩

omit [NeZero m] in
lemma append_defect (z : ZMod m → Fin r → ℤ) (w : ZMod m → Fin l → ℤ)
    (x : ZMod m × ZMod m) :
    defect (fun t => Fin.append (z t) (w t)) x = Fin.append (defect z x) (defect w x) := by
  funext i
  cases i using Fin.addCases <;>
    simp only [defect,Pi.add_apply,Pi.sub_apply,Fin.append_left,Fin.append_right]

theorem Tuple.append {z : ZMod m → Fin r → ℤ} {w : ZMod m → Fin l → ℤ}
    (hz : Tuple n z) (hw : Tuple b w) : Tuple (n+b) (fun x => Fin.append (z x) (w x)) := by
  refine ⟨Nat.add_le_add hz.1 hw.1,fun x => Denom.Exact.append_bound
    ((hz.mono (Nat.le_add_right n b)).2.1 x) ((hw.mono (Nat.le_add_left b n)).2.1 x),?_⟩
  have hh := Small.combine (show Small n (defect z) from hz.2.2)
    (show Small b (defect w) from hw.2.2) (fun a b => Fin.append a b)
  unfold Regular
  rw [show defect (fun x => Fin.append (z x) (w x)) =
      (fun x => Fin.append (defect z x) (defect w x)) from funext (append_defect z w)]
  exact hh

lemma basis_eval (x : Fin l → ℤ) :
    eval (fun j => Pi.single j (1:ℝ) : Fin l → Vec l) x = realZ x := by
  funext j
  simp [eval,Finset.sum_apply,Pi.single_apply,realZ]

#print axioms Tuple.append
#print axioms basis_eval
end Cyclic.Orders.Joint.Digits
end
