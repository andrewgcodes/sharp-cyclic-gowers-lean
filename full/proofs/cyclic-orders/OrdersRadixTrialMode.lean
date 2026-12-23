import OrdersRadixPlaceMode

/-! Each trial reads the unshifted signal and every assigned
high shift in one orbit. The common translation of the low pair
is included before sampling, so no restriction to a window is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}


abbrev Trial (T m : ℕ) := Fin T × Option (Fin m)

def trialSignal (W : Low p → ZMod P → ℂ) (z : Seed P) (x : Low p)
    (w : Fin m → ZMod P) (j : Trial T m) (b : Low p) (t : ZMod P) :=
  W (b+x) (t + (site z j.1 + selected w j.2))

theorem Mode.trials [NeZero P] [NeZero p] (h : Mode P p K n W) (hn : 1 ≤ n) (hb : 1 ≤ B)
    (hT : T ≤ 2^(B*n)) (hm : m ≤ n) (z : Seed P) (x : Low p) (w : Fin m → ZMod P) :
    Nonempty (JointReadout 3 (placedCost 3 (K+2) B) (placedRate 3 (K+2) B) n
      (trialSignal (T:=T) W z x w)) := by
  let D := Placement.trials (fun j : Trial T m => (j.1.val : ℤ))
    (fun j => trial_bound hT j.1) (fun j => j.2)
    z.1 z.2 w x 0 (fun _ => 0)
  have hm' : m+1 ≤ (K+2)*n := by rw [add_mul]; omega
  have ht := h.placed D hn hb (Nat.le_add_right K 2) hm'
  simp only [selected_zero,smul_zero,add_zero,zsmul_eq_mul,Int.cast_natCast] at ht
  exact ht

theorem trial_reference (z : Seed P) (x b : Low p) (w : Fin m → ZMod P) (j : Fin T) :
    trialSignal W z x w (j,none) b 0 = W (b+x) (site z j) := by
  simp [trialSignal,selected]

theorem trial_shift (z : Seed P) (x b : Low p) (w : Fin m → ZMod P) (j : Fin T) (i : Fin m) :
    trialSignal W z x w (j,some i) b 0 = W (b+x) (site z j + w i) := by
  simp [trialSignal,selected]

#print axioms Mode.trials
#print axioms trial_reference
#print axioms trial_shift

end Cyclic.Orders.Joint.Radix
end
