import OrdersRectifySigned

/-! On a product of integer intervals the error grows linearly
with the number of active coordinates. There is no factor for
the side lengths. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {I : Type} [Fintype I]

def cut (s : Finset I) (x : I → ℤ) (i : I) := if i ∈ s then x i else 0

omit [Fintype I] in
lemma cut_inside {N : I → ℕ} {x : I → ℤ} (h : Within N x) (s : Finset I) :
    Within N (cut s x) := by
  intro i
  unfold cut
  split
  · exact h i
  simp

omit [Fintype I] in
lemma cut_insert (s : Finset I) {i : I} (hi : i ∉ s) (x : I → ℤ) :
    cut (insert i s) x = Pi.single i (x i) + cut s x := by
  funext j
  by_cases h : j=i
  · subst j
    simp [cut,hi]
  simp [cut,h]

omit [NormedSpace ℝ E] [Fintype I] in
lemma assemble (N : I → ℕ) (f : (I → ℤ) → G) (hf : f 0 = 0)
    (ha : ∀ i j, Within N i → Within N j → Within N (i+j) → Close π R (f i+f j-f (i+j)))
    (b : I → G) (hb : ∀ i, ∀ z : ℤ, z.natAbs ≤ N i → Close π (3*R) (f (Pi.single i z)-z • b i))
    (x : I → ℤ) (hx : Within N x) (s : Finset I) :
    Close π (s.card*(4*R)) (f (cut s x) - ∑ i ∈ s, x i • b i) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : cut ∅ x = 0 := by ext i; simp [cut]
    exact ⟨0,by simp,by simp [he,hf]⟩
  | @insert i s hi ih =>
    have H := ha _ _ ((axis_iff N i (x i)).mpr (hx i)) (cut_inside hx s)
      (by rw [← cut_insert s hi];exact cut_inside hx _)
    have h := sub ((hb i _ (hx i)).add ih) H
    rw [card_insert_of_notMem hi,Nat.cast_add,cut_insert s hi,sum_insert hi]
    convert h using 1
    · ring
    abel

theorem box (h : Long π L) (N : I → ℕ) (f : (I → ℤ) → G) (hf : f 0 = 0)
    (hR : 8*R ≤ L)
    (ha : ∀ i j, Within N i → Within N j → Within N (i+j) → Close π R (f i+f j-f (i+j))) :
    ∃ b : I → G, ∀ x, Within N x →
      Close π (Fintype.card I*(4*R)) (f x - ∑ i, x i • b i) := by
  obtain ⟨b,hb⟩ := axes h N f hf hR ha
  refine ⟨b,fun x hx => ?_⟩
  have H := assemble N f hf ha b hb x hx univ
  rwa [card_univ,show cut univ x = x by funext; simp [cut]] at H

#print axioms box
end Cyclic.Orders.Joint.Rectify
end
