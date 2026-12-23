import CoordResolutionQuad
import Mathlib.Tactic.DeriveFintype

/-!
# Ordered universal group
We put translations first. A single quadratic block may also store a
linear or constant polynomial. Padding blocks to the common degree three
costs only the same cubic dimension. In these coordinates the embedding is
g ↦ (horizontal g, vertical (g · section(-u))), with a coordinate projection
as left inverse.
-/
noncomputable section
namespace Cyclic.Coord.Resolution
open Finset
set_option autoImplicit false
variable {d k : ℕ}

inductive Slot (d : ℕ)
  | X (i : Fin d)
  | A (r : Fin d) (p : Sym2 (Fin d))
  | B (r i : Fin d)
  | C (r : Fin d)
  deriving Fintype, DecidableEq

def rank : Slot d → ℕ
  | .X _ => 0
  | .A _ _ => 1
  | .B _ _ => 2
  | .C _ => 3

def wt (s : Slot d) := max 1 (rank s)

@[ext] structure Block (d : ℕ) where
  x : Vec d
  a : Fin d → Mat d
  b : Fin d → Vec d
  c : Vec d

namespace Block

variable (g h l : Block d)

def get : Slot d → ℝ
  | .X i => g.x i
  | .A r p => g.a r p
  | .B r i => g.b r i
  | .C r => g.c r

instance : Zero (Block d) := ⟨⟨0,0,0,0⟩⟩
@[simp] lemma zero_x : (0 : Block d).x = 0 := rfl
@[simp] lemma zero_a : (0 : Block d).a = 0 := rfl
@[simp] lemma zero_b : (0 : Block d).b = 0 := rfl
@[simp] lemma zero_c : (0 : Block d).c = 0 := rfl
@[simp] lemma zero_get (s : Slot d) : (0 : Block d).get s = 0 := by cases s <;> rfl

def op : Block d where
  x := g.x + h.x
  a := g.a + h.a
  b := fun r => g.b r + h.b r - lin (g.a r) h.x
  c := fun r => g.c r + h.c r + quad (g.a r) (-h.x) - dot (g.b r) h.x

def rev : Block d where
  x := -g.x
  a := -g.a
  b := fun r => -g.b r - lin (g.a r) g.x
  c := fun r => -g.c r - quad (g.a r) g.x - dot (g.b r) g.x

def eval (r : Fin d) (u : Vec d) := ev (g.a r) (g.b r) (g.c r) u

lemma ext_eval (hx : g.x = h.x) (he : ∀ r u, g.eval r u = h.eval r u) : g = h := by
  have he' (r : Fin d) := ev_unique (he r)
  exact Block.ext hx (funext (fun r => (he' r).1)) (funext (fun r => (he' r).2.1))
    (funext (fun r => (he' r).2.2))

lemma op_eval (r : Fin d) (u : Vec d) :
    (g.op h).eval r u = g.eval r (u - h.x) + h.eval r u := by
  simp only [eval,ev,op,Pi.add_apply,sub_dot,add_dot,add_quad,
    sub_eq_add_neg u h.x,quad_add,dot_add,dot_neg,lin_symm (g.a r) u h.x]
  ring

lemma assoc : (g.op h).op l = g.op (h.op l) := by
  apply ext_eval
  · simp [op,add_assoc]
  intro r u
  simp only [op_eval]
  have he : u - l.x - h.x = u - (h.op l).x := by change _ = u - (h.x+l.x); abel
  rw [he,add_assoc]

@[simp] lemma zero_op : (0 : Block d).op g = g := by
  apply ext_eval
  · simp [op]
  intro r u
  rw [op_eval]
  simp [eval,ev]

@[simp] lemma op_zero : g.op 0 = g := by
  apply ext_eval
  · simp [op]
  intro r u
  rw [op_eval]
  simp [eval,ev]

@[simp] lemma op_rev : g.op g.rev = 0 := by
  ext <;> simp [op,rev] <;> ring

def Integer : Prop := ∀ s, IsZ (g.get s)
def Small (R : ℝ) : Prop := ∀ s, |g.get s| ≤ R

lemma Integer.op {g h : Block d} (hg : g.Integer) (hh : h.Integer) : (g.op h).Integer := by
  have hA (r : Fin d) : ∀ p, IsZ (g.a r p) := fun p => hg (.A r p)
  have hx : integral h.x := fun i => hh (.X i)
  intro s
  cases s with
  | X i => exact (hg (.X i)).add (hh (.X i))
  | A r p => exact (hg (.A r p)).add (hh (.A r p))
  | B r i =>
    exact ((hg (.B r i)).add (hh (.B r i))).sub (lin_int (hA r) hx i)
  | C r =>
    have hn : integral (-h.x) := fun i => IsZ.neg (hx i)
    exact (((hg (.C r)).add (hh (.C r))).add (quad_int (hA r) hn)).sub
      (dot_int (fun i => hg (.B r i)) hx)

end Block

abbrev Idx (d k : ℕ) := Fin k × Slot d
def dim (d k : ℕ) := Fintype.card (Idx d k)

lemma dim_bound (d k : ℕ) : dim d k ≤ k * (1+d)^3 := by
  have h : Fintype.card (Sym2 (Fin d)) ≤ d*d := by
    simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin d))
  unfold dim Idx
  rw [Fintype.card_prod,Fintype.card_fin,← Fintype.card_congr (Slot.proxyTypeEquiv d)]
  apply Nat.mul_le_mul_left
  simp only [Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_fin,sum_const,card_univ,smul_eq_mul]
  nlinarith [Nat.mul_le_mul_left d h]

def order (d k : ℕ) : Fin (dim d k) ≃ Idx d k :=
  let e := (Fintype.equivFin (Idx d k)).symm
  (Tuple.sort (fun j => rank (e j).2)).trans e

def key (t : Fin k) (s : Slot d) : Fin (dim d k) := (order d k).symm (t,s)
def weight (d k : ℕ) (i : Fin (dim d k)) := wt ((order d k) i).2

@[simp] lemma weight_key (t : Fin k) (s : Slot d) : weight d k (key t s) = wt s := by
  simp [key,weight]

lemma order_mono (d k : ℕ) : Monotone (fun i => rank (order d k i).2) :=
  Tuple.monotone_sort (fun j => rank ((Fintype.equivFin (Idx d k)).symm j).2)

lemma key_lt {t u : Fin k} {s a : Slot d} (h : rank s < rank a) : key t s < key u a := by
  by_contra! h'
  have e := order_mono d k h'
  simp [key,h.not_ge] at e

def pack (p : Fin k → Block d) : Vec (dim d k) :=
  fun i => (p ((order d k) i).1).get ((order d k) i).2

def read (g : Vec (dim d k)) (t : Fin k) : Block d where
  x := fun i => g (key t (.X i))
  a := fun r p => g (key t (.A r p))
  b := fun r i => g (key t (.B r i))
  c := fun r => g (key t (.C r))

@[simp] lemma pack_key (p : Fin k → Block d) (t : Fin k) (s : Slot d) :
    pack p (key t s) = (p t).get s := by simp [pack,key]

@[simp] lemma read_get (g : Vec (dim d k)) (t : Fin k) (s : Slot d) :
    (read g t).get s = g (key t s) := by cases s <;> rfl

@[simp] lemma read_pack (p : Fin k → Block d) (t : Fin k) : read (pack p) t = p t := by
  ext <;> simp [read, Block.get]

@[simp] lemma pack_read (g : Vec (dim d k)) : pack (read g) = g := by
  ext i
  simp [pack,key]

@[simp] lemma read_zero (t : Fin k) : read (d := d) 0 t = 0 := by
  ext <;> rfl

lemma ext_read {g h : Vec (dim d k)} (he : ∀ t, read g t = read h t) : g = h :=
  (pack_read g).symm.trans ((congrArg pack (funext he)).trans (pack_read h))

lemma all_keys {P : Fin (dim d k) → Prop} (h : ∀ t s, P (key t s)) : ∀ i, P i := by
  intro i
  simpa [key] using h ((order d k) i).1 ((order d k) i).2

lemma integer_iff (g : Vec (dim d k)) :
    integral g ↔ ∀ t, (read g t).Integer := by
  simp only [Block.Integer,read_get]
  exact ⟨fun hg t s => hg _, fun h => all_keys h⟩

lemma small_iff (g : Vec (dim d k)) {R : ℝ} (hr : 0 ≤ R) :
    ‖g‖ ≤ R ↔ ∀ t, (read g t).Small R := by
  simp only [Block.Small,read_get,pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs]
  exact ⟨fun hg t s => hg _, fun h => all_keys h⟩

#print axioms Block.assoc
#print axioms Block.Integer.op
#print axioms dim_bound
end Cyclic.Coord.Resolution
