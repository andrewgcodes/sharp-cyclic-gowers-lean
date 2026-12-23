import OrdersMomentsBase
import Mathlib.Data.Fintype.Perm

/-! Counting the substitutions that survive a mixed derivative, including
all multiplicities of repeated variables. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e : ℕ} {I : Type}

abbrev Fibre (x : Fin e → I) (i : I) := {j // x j = i}

def multiplicity (x : Fin e → I) (i : I) := Fintype.card (Fibre x i)

def joinPerm (x : Fin e → I) (p : ∀ i, Equiv.Perm (Fibre x i)) (j : Fin e) :=
  (p (x j) ⟨j,rfl⟩).1

lemma joinPerm_fibre (x : Fin e → I) (p : ∀ i, Equiv.Perm (Fibre x i)) (i : I)
    (j : Fibre x i) : joinPerm x p j = (p i j).1 := by
  obtain ⟨j,rfl⟩ := j
  rfl

lemma joinPerm_preserve (x : Fin e → I) (p : ∀ i, Equiv.Perm (Fibre x i)) (j : Fin e) :
    x (joinPerm x p j) = x j := (p (x j) ⟨j,rfl⟩).2

lemma joinPerm_injective (x : Fin e → I) (p : ∀ i, Equiv.Perm (Fibre x i)) :
    Function.Injective (joinPerm x p) := by
  intro a b hab
  have h : x a = x b := (joinPerm_preserve x p a).symm.trans
    ((congrArg x hab).trans (joinPerm_preserve x p b))
  have h' : p (x b) ⟨a,h⟩ = p (x b) ⟨b,rfl⟩ := by
    apply Subtype.ext
    rw [← joinPerm_fibre,← joinPerm_fibre]
    exact hab
  exact congrArg Subtype.val ((p _).injective h')

lemma joinPerm_surj {x : Fin e → I} {r : Fin e → Fin e}
    (hr : Function.Injective r) (hx : ∀ j, x (r j) = x j) :
    ∃ p, joinPerm x p = r := by
  let f := fun i (j : Fibre x i) => (⟨r j,(hx j).trans j.2⟩ : Fibre x i)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ h => Subtype.ext (hr (congrArg Subtype.val h))
  exact ⟨fun i => Equiv.ofBijective (f i) ⟨hf i,Finite.surjective_of_injective (hf i)⟩,rfl⟩

lemma matching_count [Fintype I] (x : Fin e → I) :
    (univ.filter fun r : Fin e → Fin e => Function.Bijective r ∧ ∀ i, x (r i) = x i).card =
      ∏ i, (multiplicity x i).factorial := by
  have h : (univ : Finset (∀ i, Equiv.Perm (Fibre x i))).card =
      ∏ i, (multiplicity x i).factorial := by
    simp only [card_univ,Fintype.card_pi,Fintype.card_perm,multiplicity]
  rw [← h]
  symm
  refine card_bij (fun p _ => joinPerm x p) ?_ ?_ ?_
  · intro p _
    have hi := joinPerm_injective x p
    exact mem_filter.mpr ⟨mem_univ _,⟨hi,Finite.surjective_of_injective hi⟩,joinPerm_preserve x p⟩
  · intro p _ q _ he
    funext i
    apply Equiv.ext
    intro j
    apply Subtype.ext
    rw [← joinPerm_fibre,← joinPerm_fibre,he]
  · intro r hr
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hr
    obtain ⟨p,hp⟩ := joinPerm_surj h₁.1 h₂
    exact ⟨p,mem_univ _,hp⟩

lemma matching_necessary {x y : Fin e → I} {r : Fin e → Fin e}
    (hr : Function.Bijective r) (h : ∀ i, x (r i) = y i) :
    multiplicity y = multiplicity x := by
  funext i
  apply Fintype.card_congr
  exact (Equiv.ofBijective r hr).subtypeEquiv fun j => by
    change y j = i ↔ x (r j) = i
    rw [h]

lemma exists_word [Fintype I] (n : I → ℕ) (hn : ∑ i, n i = e) :
    ∃ x : Fin e → I, multiplicity x = n := by
  let p := Fintype.equivFinOfCardEq (α := Σ i, Fin (n i)) (n := e) (by
    simp only [Fintype.card_sigma,Fintype.card_fin,hn])
  let x := fun j => (p.symm j).1
  refine ⟨x,?_⟩
  funext i
  let f : Fin (n i) → Fibre x i := fun j => ⟨p ⟨i,j⟩,by simp [x]⟩
  have hi : Function.Injective f := by
    intro a b h
    have he : (⟨i,a⟩ : Σ i, Fin (n i)) = ⟨i,b⟩ := p.injective (congrArg Subtype.val h)
    simpa using he
  have hs : Function.Surjective f := by
    rintro ⟨j,hj⟩
    change (p.symm j).1 = i at hj
    subst i
    exact ⟨(p.symm j).2,Subtype.ext (p.apply_symm_apply j)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans (Fintype.card_fin _)

#print axioms matching_count
#print axioms exists_word
end Cyclic.Orders.Moments
end
