import OrdersRadixCommonProgression

/-! A single observation at a retained pair has a known
expectation at every shift. The site may be used repeatedly
without changing its coefficient or frequency. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n K : ℕ} {D R : Low p → Prop} {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ}
  {A : Low p → ℂ}


def testAt [NeZero P] (W : Low p → ZMod P → ℂ) (β : Low p → ZMod P)
    (b : Low p) (u v : ZMod P) := W b (v+u) * conj (chi (β b) v)

def targetAt [NeZero P] (A : Low p → ℂ) (β : Low p → ZMod P)
    (b : Low p) (u : ZMod P) := A b * chi (β b) u

theorem Measured.bdd [NeZero p] [NeZero P] (h : Measured K n D β R W A)
    (b : Low p) (u : ZMod P) : Bdd (testAt W β b u) := by
  intro v
  rw [testAt,norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact h.1.disk b _

theorem Measured.mean [NeZero p] [NeZero P] (h : Measured K n D β R W A)
    {b : Low p} (hb : R b) (u : ZMod P) :
    (𝔼 v, testAt W β b u v) = targetAt A β b u :=
  (h.2.2.2 b hb).2.2 u

theorem Measured.lower [NeZero p] [NeZero P] (h : Measured K n D β R W A)
    {b : Low p} (hb : R b) (u : ZMod P) : eps (K*n+1) ≤ ‖targetAt A β b u‖ := by
  rw [targetAt,norm_mul,norm_chi,mul_one]
  exact (h.2.2.2 b hb).2.1

#print axioms Measured.bdd
#print axioms Measured.mean
#print axioms Measured.lower

end Cyclic.Orders.Joint.Radix
end
