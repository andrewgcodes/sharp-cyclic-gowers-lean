import OrdersRadixShiftBlocks

/-! For each block it suffices to compare two points on its
orbit at high time zero. The decoder inequality then controls both
sets of samples at every trial, without a union bound. -/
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
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}


variable [NeZero P] [NeZero p]

def gapAt {k : ℕ} {S : ι → Low p → ZMod P → ℂ} (J : JointReadout k A L n S)
    (b b' : Low p) :=
  J.model.dist (visit J.model J.first J.second J.third (0 : ZMod P) b)
    (visit J.model J.first J.second J.third (0 : ZMod P) b')

theorem read_at_zero {k : ℕ} {S : ι → Low p → ZMod P → ℂ} (J : JointReadout k A L n S)
    (i : ι) (b b' : Low p) :
    ‖S i b 0 - S i b' 0‖ ≤ (2:ℝ)^(L*n) * gapAt J b b' := by
  rw [← J.exactValue i 0 b,← J.exactValue i 0 b']
  exact (J.decoder i).2 _ _

theorem trial_close {f : Fin m → ZMod P}
    (J : JointReadout 3 A L n (trialSignal (T:=T) W z x f))
    (h : (2:ℝ)^(L*n) * gapAt J b b' ≤ ε) (i : Fin m) :
    SamplesClose T z (W (b+x)) (W (b'+x)) (f i) (f i) ε := by
  constructor
  · intro j
    simpa only [trial_reference] using (read_at_zero J (j,none) b b').trans h
  intro j
  simpa only [trial_shift] using (read_at_zero J (j,some i) b b').trans h

def ShiftBlocks.Near (D : ShiftBlocks U A L n T W z x w) (b b' : Low p) (ε : ℝ) :=
  ∀ r, (2:ℝ)^(L*n) * gapAt (D.block r) b b' ≤ ε

theorem ShiftBlocks.samples (D : ShiftBlocks U A L n T W z x w)
    (h : D.Near b b' ε) (i : ι) :
    SamplesClose T z (W (b+x)) (W (b'+x)) (w i) (w i) ε := by
  rw [← D.agrees i]
  exact trial_close (D.block (D.slot i).1) (h _) (D.slot i).2

#print axioms read_at_zero
#print axioms trial_close
#print axioms ShiftBlocks.samples

end Cyclic.Orders.Joint.Radix
end
