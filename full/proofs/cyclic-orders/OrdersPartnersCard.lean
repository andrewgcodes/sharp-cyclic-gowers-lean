import OrdersBinDefs

noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {d n : ℕ}

namespace Encoding

def letter (i : Option (Fin d)) : Fin d → ℕ :=
  i.elim 0 (fun j => Pi.single j 1)

def count (u : Fin n → Option (Fin d)) : Fin d → ℕ := ∑ j, letter (u j)

lemma count_cons (i : Option (Fin d)) (u : Fin n → Option (Fin d)) :
    count (Fin.cons i u) = letter i + count u := by
  rw [count,Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,count]

lemma encode (u : Fin d → ℕ) (h : ∑ i, u i ≤ n) :
    ∃ v : Fin n → Option (Fin d), count v = u := by
  induction n generalizing u with
  | zero =>
    refine ⟨fun _ => none,?_⟩
    simp only [count,Finset.univ_eq_empty,Finset.sum_empty]
    symm
    funext i
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)
  | succ n ih =>
    by_cases hz : u = 0
    · exact ⟨fun _ => none,by simp [hz,count,letter]⟩
    obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
      by_contra! h'
      exact hz (funext fun i => Nat.eq_zero_of_le_zero (h' i))
    let w := u - Pi.single i 1
    have he : Pi.single i 1 + w = u := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [w,Pi.add_apply,Pi.sub_apply,Pi.single_eq_same]
        omega
      simp [w,hj]
    have hsum : 1 + ∑ j, w j = ∑ j, u j := by
      conv_rhs => rw [← he]
      simp [Pi.add_apply,sum_add_distrib,Pi.single_apply]
    obtain ⟨v,hv⟩ := ih w (by omega)
    exact ⟨Fin.cons (some i) v, by rw [count_cons,hv]; exact he⟩

end Encoding

/-- Each coordinate contributes at least its ordinary multiplicity.
An extra blank letter pads every multiindex to the same length. -/
theorem index_card (G : Model d) : Fintype.card (Index G) ≤ (d+1)^G.step := by
  have he (a : Index G) : ∑ i, a.val i ≤ G.step :=
    (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left (a.val i) (G.positive i))).trans a.property
  choose code hc using fun a => Encoding.encode a.val (he a)
  have hi : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    rw [← hc a,← hc b,hab]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using
    Fintype.card_le_of_injective code hi

#print axioms index_card

end Cyclic.Orders.Nil.Bin
end
