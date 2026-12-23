import OrdersMomentsBudget

/-! Expansion modulo bounded lower lists. All defect tests use only
subsets of the e prescribed increments. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e : ℕ} {H A I : Type} [AddCommGroup H] [AddCommGroup A]

lemma partialInput_insert (h : Fin e → H) (s : Fin e → Word e) (d : Word e)
    (r : Fin e → Fin e) (i j : Fin e) :
    partialInput h s (insert i d) (Function.update r i j) =
      Function.update (partialInput h s d r) i (if j ∈ s i then h j else 0) := by
  ext l
  by_cases e : l = i <;> simp [partialInput,e]

lemma partialInput_subsum (h : Fin e → H) (s : Fin e → Word e) (d : Word e)
    (r : Fin e → Fin e) (i : Fin e) : subsum h (partialInput h s d r i) := by
  unfold partialInput
  split
  · exact subsum_mask _ _ _
  · exact ⟨s i,rfl⟩

variable (Q : Budget A)

lemma Budget.one_partial {B : (Fin e → H) → A} {h : Fin e → H}
    (hz : vanishes B) (hb : localDefects Q h B)
    (s : Fin e → Word e) {d : Word e} {i : Fin e} (hi : i ∉ d) (r : Fin e → Fin e) :
    Q.holds e (B (partialInput h s d r) -
      ∑ j, B (partialInput h s (insert i d) (Function.update r i j))) := by
  let m := partialInput h s d r
  have he : Function.update m i (∑ j ∈ s i, h j) = m := by
    have h₁ : (∑ j ∈ s i, h j) = m i := by simp [m,partialInput,hi]
    rw [h₁,Function.update_eq_self]
  have hg : (∑ j, B (partialInput h s (insert i d) (Function.update r i j))) =
      ∑ j ∈ s i, B (Function.update m i (h j)) := by
    rw [show s i = univ.filter (fun j => j ∈ s i) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro j _
    rw [partialInput_insert]
    by_cases hj : j ∈ s i
    · rw [if_pos hj,if_pos hj]
    · rw [if_neg hj,if_neg hj,hz _ i (Function.update_self _ _ _)]
  have ht := Q.one_slot hz hb m (partialInput_subsum h s d r) i (s i)
  rw [he] at ht
  rw [hg]
  exact Q.mono (by simpa using card_le_univ (s i)) ht

lemma Budget.partial_bound {B : (Fin e → H) → A} {h : Fin e → H}
    (hz : vanishes B) (hb : localDefects Q h B)
    (s : Fin e → Word e) (d : Word e) :
    Q.holds (d.card * (e^e * e)) (B (fun i => ∑ j ∈ s i, h j) -
      ∑ r ∈ choices d, B (partialInput h s d r)) := by
  induction d using Finset.induction_on with
  | empty =>
    have hc : choices (∅ : Word e) = {id} := by
      ext r
      simp [choices,funext_iff]
    have he : partialInput h s ∅ id = fun i => ∑ j ∈ s i, h j := by ext; simp [partialInput]
    simp only [hc,sum_singleton,he,sub_self,card_empty,zero_mul]
    exact Q.zero
  | @insert i d hi ih =>
    have ha := Q.sum (choices d) _ (fun r _ => Q.one_partial hz hb s hi r)
    rw [sum_sub_distrib,← choices_insert hi (fun r => B (partialInput h s (insert i d) r))] at ha
    have hs := Q.add ih (Q.mono (Nat.mul_le_mul_right e (choices_card d)) ha)
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    simpa only [sub_add_sub_cancel] using hs

def expansionCost (e : ℕ) := e * (e^e * e)

theorem Budget.expand {B : (Fin e → H) → A} {h : Fin e → H}
    (hz : vanishes B) (hb : localDefects Q h B)
    (x y : Fin e → I) (t : Word e) :
    Q.holds (expansionCost e) (B (inputs x h t ∘ y) - ∑ r, B (term x y h r t)) := by
  let s := fun i => t.filter (fun j => x j = y i)
  have hc : choices (univ : Word e) = univ := by ext; simp [choices]
  have he : inputs x h t ∘ y = fun i => ∑ j ∈ s i, h j := by
    ext i
    rw [show s i = univ.filter (fun j => j ∈ t ∧ x j = y i) by ext; simp [s],sum_filter]
    rfl
  have hg (r) : partialInput h s univ r = term x y h r t := by
    ext i; simp [partialInput,s,term]
  rw [he]
  simpa only [expansionCost,hc,card_univ,Fintype.card_fin,hg] using Q.partial_bound hz hb s univ

#print axioms Budget.expand
end Cyclic.Orders.Moments
end
