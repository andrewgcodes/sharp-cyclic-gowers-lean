import SharpBalanceDefs
import SharpCoordSparse

/-! A model with a single central coordinate and independent quadratic
coefficients. Its ordered-coordinate law shifts the polynomial in the
first factor by the translation in the second. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse
open scoped Classical BigOperators
set_option autoImplicit false

abbrev lengths : Unit → ℕ := fun _ => 0
abbrev dim (r : ℕ) := Shift.dim Empty lengths r
abbrev model (r : ℕ) := Shift.model Empty lengths r ()
abbrev Elt (r : ℕ) := Shift.Elt Empty lengths r
abbrev Slot (r : ℕ) := Shift.Slot Empty lengths r

variable {d r : ℕ}
def read (r : ℕ) (x : Vec (dim r)) : Elt r := Shift.read () x
def time (r : ℕ) (x : Vec (dim r)) := (read r x).a

def center (r : ℕ) (c : ℝ) : Vec (dim r) :=
  Shift.pack () (Shift.central 0 (fun _ => c) : Elt r)

def rounded (a : Vec r) : Z r := fun i => ⌊a i + 1/2⌋
def centered (a : Vec r) := a - Vertical.realZ (rounded a)

def phase (r : ℕ) (x : Vec (dim r)) : ℂ :=
  let g := read r x
  Gowers.e (Resolution.ev g.A (g.B ()) (g.p.v ()) (-(Vertical.realZ (rounded g.a))))

def Pure (r : ℕ) (F : Regular.Readout (model r)) : Prop :=
  ∀ c x, F ((model r).leftAction (center r c) x) = Gowers.e c * F x

def Horizontal {d : ℕ} (G : Model d) (l : Z d) :=
  l ≠ 0 ∧ ∀ i, G.w i ≠ 1 → l i = 0

def Free {G : Model d} (u : ∀ p : ℕ, [NeZero p] → Cycle G p) :=
  ∀ l, Horizontal G l → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ¬∃ z : ℤ, Vertical.pairing l ((u p).path 1) = z

def signal {p : ℕ} [NeZero p] (r : ℕ) (u : Cycle (model r) p) :=
  fun x => phase r (u.rep x)

theorem dimension (r : ℕ) : dim r = r + (r+2).choose 2 := by
  rw [dim,Shift.dim_eq]
  simp only [lengths,Fintype.card_empty,Finset.sum_const_zero,Fintype.card_unit,
    mul_zero,one_mul,add_zero]
  rw [show r+2 = r+1+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right,
    Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (r+1)]
  omega

#print axioms dimension
end Cyclic.Sharp.Obstruction
end
