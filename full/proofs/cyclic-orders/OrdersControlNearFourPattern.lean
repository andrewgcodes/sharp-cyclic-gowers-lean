import OrdersApexNearFourDefs

/-! Suspension by row polynomials. The row indexed by (i,h) carries
the polynomial binom(z,h), of shifted weight wt i + h. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
variable {ι : Type} (P : Pattern ι)

abbrev Node := Σ i, Fin (4 - P.wt i)
def grade (u : Node P) := P.wt u.1 + u.2.val

lemma grade_le (u : Node P) : grade P u ≤ 3 := by
  unfold grade
  have := u.2.isLt
  omega

def raised : Pattern (Node P) where
  wt := grade P
  bound := grade_le P
  edge u v := (u.1 = v.1 ∨ P.edge u.1 v.1) ∧ grade P v < grade P u
  mark u v := P.mark u.1 v.1 ∧ grade P v < grade P u
  drop h := h.2
  trans := by
    rintro u v w ⟨hu,h⟩ ⟨hv,h'⟩
    refine ⟨?_,lt_trans h' h⟩
    rcases hu with e|e
    · rw [e];exact hv
    rcases hv with f|f
    · rw [← f];exact .inr e
    exact .inr (P.trans e f)
  sub h := ⟨.inr (P.sub h.1),h.2⟩
  left := by
    rintro u v w ⟨hu,h⟩ ⟨hv,h'⟩
    refine ⟨?_,lt_trans h' h⟩
    rcases hu with e|e
    · rw [e];exact hv
    exact P.left e hv
  right := by
    rintro u v w ⟨hu,h⟩ ⟨hv,h'⟩
    refine ⟨?_,lt_trans h' h⟩
    rcases hv with e|e
    · rw [← e];exact hu
    exact P.right hu e

def origin (i : ι) : Node P := ⟨i,0,by have := P.bound i;omega⟩
def clockRow (i : ι) (hi : P.wt i < 3) : Node P := ⟨i,1,by omega⟩

variable (m : ℕ) [NeZero m]

def oldKey (q : (raised P).Slot m) : ι ⊕ P.Slot m :=
  if h : P.edge q.val.2.1.1 q.val.2.2.1 then
    .inr ⟨(q.val.1,q.val.2.1.1,q.val.2.2.1),h,q.property.2.imp (fun e => e.1) id⟩
  else .inl q.val.2.1.1

def readKey (u : ι ⊕ P.Slot m) : Fin m × ι × ι :=
  match u with
  | .inl i => (0,i,i)
  | .inr z => z.val

lemma read_oldKey (q : (raised P).Slot m) :
    readKey P m (oldKey P m q) = (q.val.1,q.val.2.1.1,q.val.2.2.1) := by
  rw [oldKey]
  split
  · rfl
  next h =>
    have ht : q.val.1 = 0 := q.property.2.resolve_left (fun e => h (P.sub e.1))
    have hu := q.property.1.1.resolve_right h
    change (0,q.val.2.1.1,q.val.2.1.1) = _
    rw [ht,hu]

def pos (u : Node P) : Fin 4 := ⟨u.2.val,by have := u.2.isLt; omega⟩

lemma node_inj {u v : Node P} (hi : u.1 = v.1) (hp : pos P u = pos P v) : u = v := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun z : Fin 4 => z.val) hp))

def code (q : (raised P).Slot m) : (ι ⊕ P.Slot m) × Fin 4 × Fin 4 :=
  (oldKey P m q,pos P q.val.2.1,pos P q.val.2.2)

lemma code_inj : Function.Injective (code P m) := by
  intro a b h
  have he := congrArg (readKey P m) (congrArg Prod.fst h)
  change readKey P m (oldKey P m a) = readKey P m (oldKey P m b) at he
  rw [read_oldKey,read_oldKey] at he
  obtain ⟨ht,hi,hj⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact Subtype.ext (Prod.ext ht (Prod.ext
    (node_inj P hi (congrArg (fun x => x.2.1) h))
    (node_inj P hj (congrArg (fun x => x.2.2) h))))

variable [Fintype ι]

lemma dim_bound :
    (raised P).dim m ≤ 16 * (Fintype.card ι + P.dim m) := by
  refine (Fintype.card_le_of_injective _ (code_inj P m)).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  exact Nat.mul_comm _ _

omit [NeZero m] in
lemma card_node : Fintype.card (Node P) ≤ 4 * Fintype.card ι := by
  rw [Fintype.card_sigma]
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => Fintype.card (Fin (4-P.wt i))) (g := fun _ => 4)
    (fun i _ => by simp)

#print axioms dim_bound
end Clock
end Cyclic.Orders.NearFour
end
