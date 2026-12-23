import OrdersCatalogue
import OrdersGradient
import OrdersFiveEndpoints

/-! Clear the denominators in a five-pair comparison in the same
way for the visible displacement and for the value under test. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]

structure Edge (p B : ℕ) where
  head : ZMod p
  tail : ZMod p
  den : ℕ
  pos : 1 ≤ den
  bound : den ≤ B+1

def Edge.live (x : Edge p B) (P : ZMod p → Prop) := P x.head ∧ P x.tail

def Edge.reads (x : Edge p B) (f : ZMod p → V) (v : V) :=
  f x.head - f x.tail = x.den • v

def Pair.edge (q : Pair (ZMod p) B) (t : ZMod p) : Edge p B :=
  ⟨q.stop t,q.x,q.m,q.pos,q.bound⟩

def raw (B : ℕ) (x y : ZMod p) : Edge p B := ⟨x,y,1,le_rfl,by omega⟩

theorem raw_reads (B : ℕ) (x y : ZMod p) (f : ZMod p → V) :
    (raw B x y).reads f (f x-f y) := (one_smul ℕ _).symm

abbrev Frame (p B : ℕ) := Fin 5 → Edge p B

namespace Frame
variable (r : Frame p B) (b : Fin 5 → ℤ)

def scale := ∏ i, (r i).den

def except (i : Fin 5) := ∏ j ∈ univ.erase i, (r j).den

def word : Pairs p where
  plus i := (r i).head
  minus i := (r i).tail
  weight i := (except r i:ℤ) * b i

lemma cancel (i : Fin 5) : except r i * (r i).den = scale r :=
  prod_erase_mul _ _ (mem_univ i)

lemma bounds : 1 ≤ scale r ∧ scale r ≤ (B+1)^5 := by
  constructor
  · change 0 < ∏ i, (r i).den
    apply Finset.prod_pos
    exact fun i _ => (r i).pos
  apply (prod_le_prod' (s:=univ) (fun i _ => (r i).bound)).trans
  rw [prod_const,card_univ,Fintype.card_fin]

theorem small {a : ℕ} (h : ∀ i, (b i).natAbs ≤ a) (i : Fin 5) :
    ((word r b).weight i).natAbs ≤ (B+1)^5 * a := by
  have he : except r i ≤ scale r := (Nat.le_mul_of_pos_right _ (r i).pos).trans_eq (cancel r i)
  rw [word,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (he.trans (bounds r).2) (h _)

theorem available {P : ZMod p → Prop} (h : ∀ i, (r i).live P) :
    ∀ i, P ((word r b).ends i) := ((word r b).on_all P).mpr h

theorem evaluate (f : ZMod p → V) (v : Fin 5 → V)
    (h : ∀ i, (r i).reads f (v i)) :
    (word r b).value f = scale r • (∑ i, b i • v i) := by
  rw [Pairs.value,smul_sum]
  apply sum_congr rfl
  intro i _
  change ((except r i:ℤ) * b i) • (f (r i).head - f (r i).tail) = _
  rw [h i,mul_smul,natCast_zsmul,smul_comm (b i),← mul_smul,cancel]

#print axioms evaluate
end Frame
end Cyclic.Orders.Joint.Catalogue
end
