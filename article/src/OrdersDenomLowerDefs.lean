import OrdersModelCube
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.DeriveFintype

/-! Multiaffine polynomial shifts. Each block chooses either no
variable or one of its r coordinates. Direction coordinates have
weight one and precede all coefficients in the Mal'cev order. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

abbrev Label (m r : ℕ) := Fin m → Option (Fin r)
abbrev Coeff (m r : ℕ) := Label m r → ℝ
def dim (m r : ℕ) := m*r + (r+1)^m
def idx (i : Fin m) (j : Fin r) : Fin (m*r) := finProdFinEquiv (i,j)
def botLabel (m r : ℕ) : Label m r := fun _ => none

def support (α : Label m r) := univ.filter fun i => α i ≠ none

def factor (b : Vec (m*r)) (i : Fin m) (β α : Option (Fin r)) : ℝ :=
  match β, α with
  | none, none => 1
  | none, some j => b (idx i j)
  | some j, a => if a = some j then 1 else 0

def entry (b : Vec (m*r)) (β α : Label m r) :=
  ∏ i, factor b i (β i) (α i)

def shift (P : Coeff m r) (b : Vec (m*r)) : Coeff m r :=
  fun β => ∑ α, P α * entry b β α

def eval (P : Coeff m r) (x : Vec (m*r)) := shift P x (botLabel m r)

@[ext] structure Elt (m r : ℕ) where
  a : Vec (m*r)
  c : Coeff m r

def op (g h : Elt m r) : Elt m r := ⟨g.a+h.a,shift g.c h.a + h.c⟩

inductive Slot (m r : ℕ)
  | time (j : Fin (m*r))
  | coeff (α : Label m r)
  deriving Fintype

def get (g : Elt m r) : Slot m r → ℝ
  | .time j => g.a j
  | .coeff α => g.c α

def wt : Slot m r → ℕ
  | .time _ => 1
  | .coeff α => m+1-(support α).card

def priority : Slot m r → ℕ
  | .time _ => 0
  | .coeff α => m+1-(support α).card

theorem slot_card (m r : ℕ) : Fintype.card (Slot m r) = dim m r := by
  rw [← Fintype.card_congr (Slot.proxyTypeEquiv m r)]
  simp [dim,Label]

def order (m r : ℕ) : Fin (dim m r) ≃ Slot m r :=
  let e := (Fintype.equivFinOfCardEq (slot_card m r)).symm
  (Tuple.sort (fun j => priority (e j))).trans e

def key (s : Slot m r) := (order m r).symm s

def weight (m r : ℕ) (i : Fin (dim m r)) := wt (order m r i)

def pack (g : Elt m r) : Vec (dim m r) := fun i => get g (order m r i)

def read (m r : ℕ) (x : Vec (dim m r)) : Elt m r :=
  ⟨fun i => x (key (.time i : Slot m r)), fun α => x (key (.coeff α))⟩

def time (m r : ℕ) (x : Vec (dim m r)) : Vec (m*r) := (read m r x).a

def center (m r : ℕ) (t : ℝ) : Vec (dim m r) :=
  pack (⟨0,Pi.single (botLabel m r) t⟩ : Elt m r)

def Integral (g : Elt m r) : Prop := integral g.a ∧ ∀ α, ∃ z : ℤ, g.c α = (z:ℝ)

theorem keys {P : Fin (dim m r) → Prop} (h : ∀ s : Slot m r, P (key s)) :
    ∀ i, P i := by
  intro i
  simpa [key] using h (order m r i)

theorem key_injective : Function.Injective (key (m:=m) (r:=r)) := (order m r).symm.injective

@[simp] theorem weight_key (s : Slot m r) : weight m r (key s) = wt s := by
  simp [weight,key]

@[simp] theorem pack_key (g : Elt m r) (s : Slot m r) : pack g (key s) = get g s := by
  simp [pack,key]

@[simp] theorem read_get (x : Vec (dim m r)) (s : Slot m r) :
    get (read m r x) s = x (key s) := by cases s <;> rfl

@[simp] theorem read_pack (g : Elt m r) : read m r (pack g) = g := by
  apply Elt.ext
  · exact funext fun i => pack_key g (.time i)
  · exact funext fun α => pack_key g (.coeff α)

@[simp] theorem pack_read (m r : ℕ) (x : Vec (dim m r)) : pack (read m r x) = x := by
  funext i; simp [pack,key]

@[simp] theorem time_pack (g : Elt m r) : time m r (pack g) = g.a := by rw [time,read_pack]

theorem integral_pack (g : Elt m r) : integral (pack g) ↔ Integral g := by
  constructor
  · intro h
    have hh (s : Slot m r) : ∃ z : ℤ, get g s = (z:ℝ) := by rw [← pack_key]; exact h _
    exact ⟨fun j => hh (.time j),fun α => hh (.coeff α)⟩
  · intro h i; revert i
    refine keys ?_
    intro s
    rw [pack_key]
    cases s with
    | time j => exact h.1 j
    | coeff α => exact h.2 α

theorem integral_read {x : Vec (dim m r)} (hx : integral x) :
    Integral (read m r x) := (integral_pack _).mp (by rw [pack_read]; exact hx)

#print axioms slot_card
#print axioms integral_pack
end Cyclic.Orders.Nil.Lower
end
