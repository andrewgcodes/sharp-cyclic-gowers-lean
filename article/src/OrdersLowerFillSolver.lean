import OrdersLowerFillAxis
import OrdersLowerFillProject

/-! Combine the one-dimensional primitives in a fixed order. First a
signed coordinate is evaluated on its own axis, then the two partial
vectors are joined. Changing the order is unnecessary. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {B : Balls V} {b N D t : ℕ}

def price (b N : ℕ) := b*(30*(N+1)^2+8)+1

def Local (B : Balls V) (D N : ℕ) (C : Pair (L b) V) :=
  ∀ x y, Box N x → Box N y → B.near D (C x y)

abbrev Tree (b : ℕ) (V : Type) [AddCommGroup V] := L b → (Pair (L b) V →+ V)

structure Solver (B : Balls V) (N : ℕ) (s : Finset (Fin b)) (J : Tree b V) : Prop where
  recover : ∀ f : L b → V, ∀ x, J x (delta f) =
    f (proj s x) - ∑ i ∈ s, x i • f (axis i 1)
  small : ∀ {D} {C : Pair (L b) V}, Local B D N C → ∀ x, Box N x →
    B.near (price s.card N * D) (J x C)
  solve : ∀ {D} {C : Pair (L b) V}, Sym C → Assoc B D (Box (N+2)) C →
    ∀ x y, Box N x → Box N y →
    B.near (price s.card N * D) (delta (fun z => J z C) x y - C (proj s x) (proj s y))

lemma nil_solver (B : Balls V) (N : ℕ) :
    Solver B N (∅ : Finset (Fin b)) (fun _ => -valAt 0 0) := by
  constructor
  · intro f x
    simp [delta]
  · intro D C h x _
    simp only [price,card_empty,zero_mul,zero_add,one_mul,AddMonoidHom.neg_apply,valAt_apply]
    exact B.inv (h _ _ box_zero box_zero)
  intro D C _ _ x y _ _
  simp only [delta,proj_nil,AddMonoidHom.neg_apply,valAt_apply]
  exact change_near (B.zero _) (by abel)

def prepend (i : Fin b) (s : Finset (Fin b)) (J : Tree b V) : Tree b V :=
  fun x => (tree (x i)).comp (restrict i) + J x + valAt (axis i (x i)) (proj s x)

lemma prepend_apply (i : Fin b) (s : Finset (Fin b)) (J : Tree b V) (x : L b)
    (C : Pair (L b) V) : prepend i s J x C =
    tree (x i) (restrict i C) + J x C + C (axis i (x i)) (proj s x) := rfl

lemma restrict_assoc {C : Pair (L b) V} (i : Fin b) (hc : Assoc B D (Box (N+2)) C) :
    Assoc B D (InRange (4*2^N)) (restrict i C) := by
  have h (a : ℤ) (ha : InRange (4*2^N) a) : Box (N+2) (axis i a) := by
    apply axis_box
    rw [← bit_range,pow_add,mul_comm]
    exact ha
  intro x y z hx hy hz
  simpa only [assoc,restrict_apply,map_add] using hc _ _ _ (h _ hx) (h _ hy) (h _ hz)

variable [Module ℚ V] (hB : Short.Lift.Stable B)
include hB

lemma prepend_solver {i : Fin b} {s : Finset (Fin b)} {J : Tree b V}
    (hi : i ∉ s) (h : Solver B N s J) : Solver B N (insert i s) (prepend i s J) := by
  constructor
  · intro f x
    rw [prepend_apply,restrict_delta,tree_delta,h.recover,proj_insert hi,sum_insert hi]
    simp only [Function.comp_apply,delta]
    abel
  · intro D C hc x hx
    have ht := tree_small (C := restrict i C) hB
      (fun _ _ ha hb => hc _ _ (axis_box i (bit_range.mp ha)) (axis_box i (bit_range.mp hb))) (hx i)
    rw [prepend_apply,card_insert_of_notMem hi]
    refine B.mono ?_ (B.triangle (B.triangle ht (h.small hc x hx))
      (hc _ _ (axis_box i (hx i)) (proj_box s hx)))
    unfold price
    nlinarith [Nat.zero_le (N^2*D)]
  intro D C hs hc x y hx hy
  have hi' : Sym (restrict i C) := fun a b => hs _ _
  have htree := (tree_binary hi' (restrict_assoc i hc)).signed hB
    (bit_range.mpr (hx i)) (bit_range.mpr (hy i))
  have h₁ := axis_box i (hx i)
  have h₂ := axis_box i (hy i)
  have h₃ := proj_box s hx
  have h₄ := proj_box s hy
  have hswap := hc.swap hs (h₁.up (by omega)) (h₃.up (by omega)) (h₂.up (by omega))
    (h₄.up (by omega)) ((h₂.add h₄).up (by omega)) ((h₃.add h₄).up (by omega))
  have hsum := B.minus (B.triangle htree (h.solve hs hc x y hx hy)) hswap
  rw [card_insert_of_notMem hi]
  refine B.mono ?_ (change_near hsum ?_)
  · unfold price; exact le_of_eq (by ring)
  simp only [delta,prepend_apply,Pi.add_apply,proj_add,map_add,proj_insert hi,err,
    Pi.sub_apply,restrict_apply,swap]
  abel

theorem solver (b N : ℕ) : ∃ J : Tree b V, Solver B N univ J := by
  suffices ∀ s : Finset (Fin b), ∃ J : Tree b V, Solver B N s J from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,nil_solver B N⟩
  | @insert i s hi ih =>
    obtain ⟨J,hJ⟩ := ih
    exact ⟨_,prepend_solver hB hi hJ⟩

#print axioms solver
end Cyclic.Orders.Agreement.Primitive
end
