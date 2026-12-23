import OrdersBracketNearFourDefs
import Mathlib.GroupTheory.Index

/-! Dense differences generate a subgroup of small index and small
diameter. If the ball is still growing, a translate of the original
set fits disjointly in the next two layers of the enlarged ball. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {G : Type} [AddCommGroup G] (S : Finset G)

abbrev Pair (S : Finset G) := ↥S × ↥S

def diff (e : Pair S) : G := e.1.val - e.2.val

def value (l : List (Pair S)) := (l.map (diff S)).sum

lemma value_cons (e : Pair S) (l : List (Pair S)) :
    value S (e::l) = diff S e + value S l := by simp [value]

def Reach (j : ℕ) (x : G) := ∃ l : List (Pair S), l.length ≤ j ∧ value S l = x

lemma reach_zero (j : ℕ) : Reach S j 0 := ⟨[],Nat.zero_le _,rfl⟩

lemma reach_step {j : ℕ} {x : G} (h : Reach S j x) (e : Pair S) :
    Reach S (j+1) (diff S e + x) := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨e::l,Nat.succ_le_succ hl,value_cons _ _ _⟩

lemma reach_mono {i j : ℕ} {x : G} (h : Reach S i x) (hij : i ≤ j) :
    Reach S j x := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨l,hl.trans hij,rfl⟩

def generated : AddSubgroup G where
  carrier := Set.range (value S)
  zero_mem' := ⟨[],rfl⟩
  add_mem' := by
    rintro _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨l ++ m,by simp [value]⟩
  neg_mem' := by
    rintro _ ⟨l,rfl⟩
    refine ⟨l.map Prod.swap,?_⟩
    induction l with
    | nil => simp [value]
    | cons e l ih =>
      rw [List.map_cons,value_cons,value_cons,ih]
      unfold diff
      simp only [Prod.fst_swap,Prod.snd_swap]
      abel

lemma stabilize (j : ℕ) (h : ∀ x, Reach S (j+1) x → Reach S j x) :
    ∀ x ∈ generated S, Reach S j x := by
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => exact reach_zero _ _
  | cons e l ih =>
    rw [value_cons]
    exact h _ (reach_step _ ih e)

variable [Fintype G]

def thick (j : ℕ) := univ.filter fun z => ∃ a ∈ S, Reach S j (z-a)

lemma thick_start : S.card ≤ (thick S 0).card := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,x,hx,by rw [sub_self]; exact reach_zero _ _⟩

lemma thick_grow {j : ℕ} {x : G} (hx : Reach S (j+2) x) (hn : ¬ Reach S (j+1) x) :
    (thick S j).card + S.card ≤ (thick S (j+2)).card := by
  have hd : Disjoint (thick S j) (S.image (x + ·)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy'
    obtain ⟨b,hb,h⟩ := (mem_filter.mp hy).2
    apply hn
    convert reach_step S h (⟨b,hb⟩,⟨a,ha⟩) using 1
    change x = b-a + (x+a-b)
    abel
  rw [← card_image_of_injective S (add_right_injective x),← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hy with h|h
  · obtain ⟨a,ha,h⟩ := (mem_filter.mp h).2
    exact ⟨a,ha,reach_mono _ h (by omega)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact ⟨a,ha,by rwa [add_sub_cancel_right]⟩

lemma card_pos (h : Fintype.card G ≤ B * S.card) : 0 < S.card := by
  by_contra! hs
  have := Fintype.card_pos (α := G)
  rw [Nat.eq_zero_of_le_zero hs,mul_zero] at h
  omega

lemma diameter (h : Fintype.card G ≤ B * S.card) :
    ∀ x ∈ generated S, Reach S (2*B) x := by
  by_contra hn
  have growth (j : ℕ) (hj : j < B) :
      (thick S (2*j)).card + S.card ≤ (thick S (2*(j+1))).card := by
    have hh : ¬∀ x, Reach S (2*j+1+1) x → Reach S (2*j+1) x :=
      fun hstab => hn (fun x hx => reach_mono S (stabilize S _ hstab x hx) (by omega))
    push Not at hh
    obtain ⟨x,hx,hn⟩ := hh
    rw [Nat.mul_succ]
    exact thick_grow S hx hn
  have low : ∀ j ≤ B, (j+1)*S.card ≤ (thick S (2*j)).card := by
    intro j hj
    induction j with
    | zero => simpa using thick_start S
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (growth j hj)
  have ht := (low B le_rfl).trans (card_le_univ _)
  rw [Nat.succ_mul] at ht
  have := card_pos S h
  omega

theorem multiple (h : Fintype.card G ≤ B * S.card) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ x : G, Reach S (2*B) (q • x) := by
  have hs := card_pos S h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hs
  let J := generated S
  have hcard : S.card ≤ Nat.card J := by
    let t : (↥S) → J := fun x =>
      ⟨x.val - a,show x.val - a ∈ generated S from
        ⟨[(x,⟨a,ha⟩)],by simp [value,diff]⟩⟩
    have ht : Function.Injective t := by
      intro x y hxy
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hxy))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Nat.card_le_card_of_injective _ ht
  have he := J.index_mul_card
  rw [Nat.card_eq_fintype_card (α := G)] at he
  refine ⟨J.index,?_,?_,fun x => diameter S h _ (J.nsmul_index_mem x)⟩
  · by_contra! hzero
    rw [show J.index = 0 by omega,zero_mul] at he
    exact (Fintype.card_pos (α := G)).ne he
  · exact Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left J.index hcard).trans (he.le.trans h)) hs

#print axioms diameter
#print axioms multiple
end ShortGrid
end Cyclic.Orders.NearFour
end
