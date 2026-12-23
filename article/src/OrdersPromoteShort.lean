import OrdersMomentsBudget
import ShortLiftCompression

/-! Padded signed sums over a specified alphabet. Their radii count
letters, including multiplicities, without any division in the target. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Moments
open scoped Classical
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {S : Set V} {x y : V} {C D : ℕ}

def ShortSum (S : Set V) (C : ℕ) (x : V) : Prop :=
  ∃ v : Fin C → V, (∀ i, v i = 0 ∨ v i ∈ S ∨ -v i ∈ S) ∧ ∑ i, v i = x

namespace ShortSum

lemma zero (S : Set V) (C : ℕ) : ShortSum S C 0 :=
  ⟨fun _ => 0,fun _ => Or.inl rfl,by simp⟩

lemma one (hx : x ∈ S) : ShortSum S 1 x :=
  ⟨fun _ => x,fun _ => Or.inr (.inl hx),by simp⟩

lemma neg (hx : ShortSum S C x) : ShortSum S C (-x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  refine ⟨fun i => -f i,fun i => ?_,sum_neg_distrib f⟩
  change -f i = 0 ∨ -f i ∈ S ∨ - -f i ∈ S
  rcases hf i with h|h|h
  · exact Or.inl (by rw [h,neg_zero])
  · exact Or.inr (.inr (by rwa [neg_neg]))
  exact Or.inr (.inl h)

lemma add (hx : ShortSum S C x) (hy : ShortSum S D y) : ShortSum S (C+D) (x+y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  let v : Fin C ⊕ Fin D → V := Sum.elim f g
  refine ⟨v ∘ finSumFinEquiv.symm,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact hf j
    | inr j => exact hg j
  exact (Fintype.sum_equiv finSumFinEquiv.symm _ v (fun _ => rfl)).trans
    (Fintype.sum_sum_type v)

lemma mono (hx : ShortSum S C x) (hle : C ≤ D) : ShortSum S D x := by
  simpa [Nat.add_sub_of_le hle] using hx.add (zero S (D-C))

def balls (S : Set V) : Balls V where
  near := ShortSum S
  zero := zero S
  inv := fun h => h.neg
  mono := fun h e => e.mono h
  triangle := fun hx hy => hx.add hy

theorem alphabet (T : Finset V) (C : ℕ) :
    ∃ U : Finset V, U.card ≤ (2*T.card+1)^C ∧ ∀ x, ShortSum (T : Set V) C x → x ∈ U := by
  let Y := insert (0:V) (T ∪ T.image Neg.neg)
  have hcard : Y.card ≤ 2*T.card+1 := by
    have := card_union_le T (T.image Neg.neg)
    have := card_image_le (f := Neg.neg) (s := T)
    exact (card_insert_le _ _).trans (by omega)
  let p := fun f : Fin C → Y => ∑ i, (f i).val
  refine ⟨univ.image p,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left hcard C
  intro x hx
  obtain ⟨f,hf,rfl⟩ := hx
  have h (i) : f i ∈ Y := by
    rcases hf i with hz|hy|hy
    · rw [hz]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ hy)
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨-f i,hy,neg_neg _⟩))
  exact mem_image.mpr ⟨fun i => ⟨f i,h i⟩,mem_univ _,rfl⟩

end ShortSum

namespace Repair
def budget (B : Balls V) : Budget V where
  holds := B.near
  zero := B.zero _
  mono := B.mono
  neg := B.inv
  add := B.triangle

lemma signed_near (B : Balls V) {k : ℕ} (g : Word k → V) (h : ∀ i, B.near D (g i)) :
    B.near (2^k*D) (signed univ g) := (budget B).alt g h

end Repair

#print axioms ShortSum.alphabet
#print axioms Repair.signed_near
end Cyclic.Orders.Agreement
end
