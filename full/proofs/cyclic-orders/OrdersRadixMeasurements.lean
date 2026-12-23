import OrdersRadixCommonPrime

/-! Store the measured data once per projection.
All requests for a given projection use its same translation,
frequency, high samples and coefficient function. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}
variable {width : Fin r → ℕ} {q : (i : Fin r) → Low p → Fin (width i) → ℝ}
  {ε : ℝ}
open NearFour.Sweep (Seed)
variable {j : ℕ} {X : Type}


abbrev Requests (width : Fin r → ℕ) := Σ i, Fin (width i)

structure Measurements (p P : ℕ) {r : ℕ} (width : Fin r → ℕ) where
  move : Fin r → Low p
  marked : Fin r → Low p → Prop
  retained : Fin r → Low p → Prop
  freq : Fin r → Low p → ZMod P
  shiftAt : (i : Fin r) → Fin (width i) → ZMod P
  signal : Fin r → Low p → ZMod P → ℂ
  amplitude : Fin r → Low p → ℂ

namespace Measurements
variable (M : Measurements p P width)

def input (axis : Fin r → Fin 3) (x : Point (ZMod p)) (t : Requests width) :=
  pairAt (axis t.1) x - M.move t.1

def frequency (t : Requests width) (z : Low p) := M.freq t.1 (z+M.move t.1)

def shifts (_ : Point (ZMod p)) (t : Requests width) := M.shiftAt t.1 t.2

def Valid [NeZero p] [NeZero P] (a n : ℕ) (axis : Fin r → Fin 3)
    (q : (i : Fin r) → Low p → Fin (width i) → ℝ) (E : Point (ZMod p) → Prop) : Prop :=
  ∀ i : Fin r,
    Calibrates (q i) (eps (n+10)) (M.freq i) (M.shiftAt i) ∧
    Measured (fee (density a i.val)) n (M.marked i) (fun z => M.freq i (z+M.move i))
      (M.retained i) (M.signal i) (M.amplitude i) ∧
    ∀ x, E x → M.retained i (pairAt (axis i) x-M.move i)

end Measurements

theorem collect [NeZero p] [NeZero P] {u : (i : Fin r) → Fin (width i) → ZMod P}
    (h : ∀ i : Fin r, Calibrates (q i) (eps (n+10)) (β i) (u i) ∧
      Acquired (fee (density a i.val)) n E (axis i) (β i)) :
    ∃ M : Measurements p P width, M.Valid a n axis q E := by
  have he := fun i => (h i).2
  unfold Acquired at he
  choose t L R W A hM using he
  exact ⟨⟨t,L,R,β,u,W,A⟩,fun i => ⟨(h i).1,hM i⟩⟩

#print axioms collect

end Cyclic.Orders.Joint.Radix
end
