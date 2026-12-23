import OrdersFibreDilate
import OrdersMomentsBudget

/-! Expand one coordinate at a time. The empty sum uses the cost
of the defect at zero, allowing nonvanishing slot functions. -/

noncomputable section
namespace Cyclic.Orders.Agreement.Coarse
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {m k : ℕ}

namespace Diagonal
variable (Q : Budget V)

def cost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => n+1 + n * cost n m

lemma single {I : Type} (f : H → V) (hf : ∀ x y, Q.holds 1 (Cube.defect f x y))
    (s : Finset I) (h : I → H) :
    Q.holds (s.card+1) (f (∑ i ∈ s, h i) - ∑ i ∈ s, f (h i)) := by
  induction s using Finset.induction_on with
  | empty => simpa [Cube.defect] using hf 0 0
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi]
    convert Q.add ih (Q.neg (hf (h i) (∑ j ∈ s, h j))) using 1
    unfold Cube.defect
    abel

lemma head (F : (Fin (m+1) → H) → V)
    (hf : ∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b))
    (x : Fin m → H) (a b : H) :
    Q.holds 1 (Cube.defect (fun y => F (Fin.cons y x)) a b) := by
  simpa only [line,Cube.defect,Fin.update_cons_zero] using hf 0 (Fin.cons 0 x) a b

lemma tail (F : (Fin (m+1) → H) → V)
    (hf : ∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b))
    (z : H) (i : Fin m) (x : Fin m → H) (a b : H) :
    Q.holds 1 (Cube.defect (line (fun y => F (Fin.cons z y)) i x) a b) := by
  simpa only [line,Cube.defect,Fin.cons_update] using hf i.succ (Fin.cons z x) a b

lemma split {I : Type} [Fintype I] (g : (Fin (m+1) → I) → V) :
    ∑ r, g r = ∑ i, ∑ r : Fin m → I, g (Fin.cons i r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => I)).sum_comp g,Fintype.sum_prod_type]
  rfl

theorem expand {I : Type} [Fintype I] (h : I → H) (F : (Fin m → H) → V)
    (hf : ∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b)) :
    Q.holds (cost (Fintype.card I) m)
      (F (fun _ => ∑ i, h i) - ∑ r : Fin m → I, F (h ∘ r)) := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique (f := fun r : Fin 0 → I => F (h ∘ r)),Subsingleton.elim (h ∘ default : Fin 0 → H) (fun _ => ∑ i, h i),sub_self]
    exact Q.zero
  | succ m ih =>
    let x : Fin m → H := fun _ => ∑ i, h i
    have h₁ := single Q (fun z => F (Fin.cons z x)) (head Q F hf x) univ h
    have h₂ := Q.sum univ _ (fun i _ =>
      ih (fun y => F (Fin.cons (h i) y)) (tail Q F hf (h i)))
    rw [sum_sub_distrib,card_univ] at h₂
    rw [card_univ] at h₁
    have h₃ := Q.add h₁ h₂
    rw [sub_add_sub_cancel] at h₃
    have hx : Fin.cons (∑ i, h i) x = (fun _ : Fin (m+1) => ∑ i, h i) := by
      funext j; cases j using Fin.cases <;> simp [x]
    have hh (i) (r : Fin m → I) : h ∘ Fin.cons i r = Fin.cons (h i) (h ∘ r) := by
      funext j; cases j using Fin.cases <;> simp
    rw [hx] at h₃
    rw [split (fun r => F (h ∘ r))]
    simpa only [hh,cost] using h₃

def pick (c : Params k H) (w : Word k) : Option (Fin k) → H
  | none => c.2
  | some i => if i ∈ w then c.1 i else 0

lemma pick_sum (c : Params k H) (w : Word k) : ∑ i, pick c w i = slot w c := by
  rw [Fintype.sum_option]
  simp [pick,slot,Gowers.vertex]

lemma signed_alt (f : Word k → V) : signed univ f = alt f := by
  rw [signed,powerset_univ];rfl

theorem alternating (F : (Fin m → H) → V)
    (hf : ∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b)) (c : Params k H) :
    Q.holds (2^k * cost (k+1) m)
      (alt (fun w => F (fun _ => slot w c)) -
        ∑ r : Fin m → Option (Fin k), signed univ (fun w => F (pick c w ∘ r))) := by
  have h := Q.alt _ (fun w => expand Q (pick c w) F hf)
  simp only [Fintype.card_option,Fintype.card_fin,pick_sum] at h
  rw [signed_sub,signed_alt,signed_sum _ (fun w r => F (pick c w ∘ r))] at h
  exact h

#print axioms alternating
end Diagonal

end Cyclic.Orders.Agreement.Coarse
end
