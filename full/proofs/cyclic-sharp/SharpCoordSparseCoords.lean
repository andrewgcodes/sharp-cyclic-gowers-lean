import SharpCoordSparseDefs
import Mathlib.Tactic.DeriveFintype

/-! A weight-sorted indexing with one triangular quadratic array, shared
between all active variables. No nonemptiness of the horizontal blocks
or positive length of any wedge decomposition is assumed. -/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord Finset
set_option autoImplicit false

variable {ι κ : Type} {t : ι → ℕ} {r : ℕ}

inductive Slot (κ : Type) (t : ι → ℕ) (r : ℕ)
  | time (j : Fin r)
  | x (k : κ)
  | s (i : ι) (h : Fin (t i))
  | tc (i : ι) (h : Fin (t i))
  | v (i : ι)
  | aff (i : ι) (j : Fin r)
  | quad (q : Sym2 (Fin r))
  deriving Fintype

def get (g : Elt κ t r) : Slot κ t r → ℝ
  | .time j => g.a j
  | .x k => g.p.x k
  | .s i h => g.p.s i h
  | .tc i h => g.p.tcoord i h
  | .v i => g.p.v i
  | .aff i j => g.B i j
  | .quad q => g.A q

lemma ext_get {g h : Elt κ t r} (he : ∀ s, get g s = get h s) : g = h :=
  Elt.ext (funext (fun j => he (.time j)))
    (Point.eq_of_fields (funext (fun k => he (.x k)))
      (funext (fun i => funext (fun j => he (.s i j))))
      (funext (fun i => funext (fun j => he (.tc i j)))) (funext fun i => he (.v i)))
    (funext (fun i => funext (fun j => he (.aff i j)))) (funext (fun q => he (.quad q)))

variable [DecidableEq ι] (τ : ι)

def priority : Slot κ t r → ℕ
  | .time _ => 0
  | .x _ | .s _ _ => 1
  | .tc _ _ => 2
  | .quad _ => 3
  | .aff i _ => if i = τ then 4 else 3
  | .v i => if i = τ then 5 else 4

def centerWt (i : ι) := if i = τ then 3 else (2 : ℕ)
def wt : Slot κ t r → ℕ
  | .time _ | .x _ | .s _ _ | .tc _ _ | .quad _ => 1
  | .v i => centerWt τ i
  | .aff i _ => centerWt τ i - 1

lemma wt_eq (s : Slot κ t r) :
    wt τ s = if priority τ s ≤ 3 then 1 else if priority τ s = 4 then 2 else 3 := by
  cases s with
  | aff i j | v i => by_cases h : i = τ <;> simp [wt,centerWt,priority,h]
  | _ => simp [wt,priority]

lemma wt_mono {s a : Slot κ t r} (h : priority τ s ≤ priority τ a) : wt τ s ≤ wt τ a := by
  rw [wt_eq,wt_eq]
  split_ifs <;> omega

variable [Fintype ι] [Fintype κ]

def dim (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) := Fintype.card (Slot κ t r)

omit [DecidableEq ι] in
lemma dim_eq (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) :
    dim κ t r = r + Fintype.card κ + 2*(∑ i, t i) + Fintype.card ι*(1+r) + r*(r+1)/2 := by
  rw [dim,← Fintype.card_congr (Slot.proxyTypeEquiv κ t r)]
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Sym2.card,Nat.choose_two_right,
    Nat.add_sub_cancel,sum_const,card_univ,smul_eq_mul]
  rw [Nat.mul_comm (r+1) r]
  ring

def order (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) :
    Fin (dim κ t r) ≃ Slot κ t r :=
  let e := (Fintype.equivFin (Slot κ t r)).symm
  (Tuple.sort (fun j => priority τ (e j))).trans e

def key (a : Slot κ t r) := (order τ κ t r).symm a
def weight (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) (i : Fin (dim κ t r)) :=
  wt τ (order τ κ t r i)

@[simp] lemma weight_key (a : Slot κ t r) : weight τ κ t r (key τ a) = wt τ a := by
  simp [weight,key]

lemma order_mono (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) :
    Monotone (fun i => priority τ (order τ κ t r i)) :=
  Tuple.monotone_sort (fun j => priority τ ((Fintype.equivFin (Slot κ t r)).symm j))

lemma key_mono {a b : Slot κ t r} (h : key τ a ≤ key τ b) : priority τ a ≤ priority τ b := by
  simpa [key] using order_mono τ κ t r h

lemma keys {P : Fin (dim κ t r) → Prop} (h : ∀ s : Slot κ t r, P (key τ s)) :
    ∀ i, P i := by
  intro i
  simpa [key] using h (order τ κ t r i)

def pack (g : Elt κ t r) : Vec (dim κ t r) := fun i => get g (order τ κ t r i)
def read (y : Vec (dim κ t r)) : Elt κ t r where
  a j := y (key τ (Slot.time j : Slot κ t r))
  p := { x := fun k => y (key τ (Slot.x k : Slot κ t r))
         s := fun i h => y (key τ (Slot.s i h : Slot κ t r))
         tcoord := fun i h => y (key τ (Slot.tc i h : Slot κ t r))
         v := fun i => y (key τ (Slot.v i : Slot κ t r)) }
  B i j := y (key τ (Slot.aff i j : Slot κ t r))
  A q := y (key τ (Slot.quad q : Slot κ t r))

@[simp] lemma pack_key (g : Elt κ t r) (s : Slot κ t r) : pack τ g (key τ s) = get g s := by
  simp [pack,key]

@[simp] lemma read_get (y : Vec (dim κ t r)) (s : Slot κ t r) :
    get (read τ y) s = y (key τ s) := by cases s <;> rfl

@[simp] lemma read_pack (g : Elt κ t r) : read τ (pack τ g) = g :=
  ext_get fun _ => by rw [read_get,pack_key]

@[simp] lemma pack_read (y : Vec (dim κ t r)) : pack τ (read τ y) = y := by
  funext i; simp [pack,key]

lemma pack_inj {g h : Elt κ t r} (he : pack τ g = pack τ h) : g = h := by
  simpa using congrArg (read τ) he

lemma read_inj {x y : Vec (dim κ t r)} (he : read τ x = read τ y) : x = y := by
  simpa using congrArg (pack τ) he

theorem integral_pack (g : Elt κ t r) : integral (pack τ g) ↔ Integral g := by
  constructor
  · intro h
    have hi (s : Slot κ t r) : Whole (get g s) := by rw [← pack_key τ]; exact h _
    exact ⟨fun j => hi (.time j),⟨fun k => hi (.x k),fun i j => hi (.s i j),
      fun i j => hi (.tc i j),fun i => hi (.v i)⟩,fun i j => hi (.aff i j),fun q => hi (.quad q)⟩
  · rintro ⟨ha,⟨hx,hs,ht,hv⟩,hb,hq⟩
    unfold integral
    refine keys τ (κ := κ) (t := t) (r := r) ?_
    intro s
    rw [pack_key]
    cases s with
    | time j => exact ha j
    | x k => exact hx k
    | s i h => exact hs i h
    | tc i h => exact ht i h
    | v i => exact hv i
    | aff i j => exact hb i j
    | quad q => exact hq q

theorem integral_eval_iff (g : Elt κ t r) :
    integral (pack τ g) ↔ integral g.a ∧ ∀ u, integral u → Lattice (eval τ g u) :=
  (integral_pack τ _).trans (integral_eval τ _)

#print axioms dim_eq
#print axioms integral_pack
#print axioms integral_eval_iff
end Cyclic.Sharp.Sparse.Shift
