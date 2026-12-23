import OrdersDefs
import GowersOrthogonality
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Integer cochains at arbitrary order. A set of active axes lets us treat
upper faces without renumbering. The other steps are dummy variables. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

abbrev Steps (k : ℕ) (H : Type) := Fin k → H

def pin (i : Fin k) (b : H) : Steps k H := fun j => if j = i then b else 0

def mask (u : Word k) (h : Steps k H) : Steps k H := fun j => if j ∈ u then h j else 0

def grow (i : Fin k) (c : Params k H) (b : H) : Params k H :=
  (c.1 + pin i b, c.2)

def tail (i : Fin k) (c : Params k H) (b : H) : Params k H :=
  (Function.update c.1 i b, c.2 + c.1 i)

def move (u : Word k) (c : Params k H) (t : Steps k H) : Params k H :=
  (t - mask u c.1, slot u c)

def signed (s : Word k) (f : Word k → A) : A :=
  ∑ u ∈ s.powerset, ((-1 : ℤ)^u.card) • f u

def diff (s : Word k) (f : H → A) (c : Params k H) : A :=
  signed s fun u => f (slot u c)

def predict (s : Word k) (r : Params k H → A) (c : Params k H) (t : Steps k H) : A :=
  signed s fun u => r (move u c t)

def Split (s : Word k) (r : Params k H → A) (i : Fin k) (c : Params k H) (b : H) : Prop :=
  r (grow i c b) = r c + if i ∈ s then r (tail i c b) else 0

def Approx [Fintype H] (s : Word k) (r : Params k H → A) (η : ℝ) : Prop :=
  ∀ i, pr (fun z : Params k H × H => ¬Split s r i z.1 z.2) ≤ η

lemma slot_eq (u : Word k) (c : Params k H) : slot u c = c.2 + ∑ j ∈ u, c.1 j := rfl

lemma slot_insert {i : Fin k} {u : Word k} (hi : i ∉ u) (c : Params k H) :
    slot (insert i u) c = slot u c + c.1 i := by
  rw [slot_eq, sum_insert hi, slot_eq]
  abel

lemma slot_congr (u : Word k) {c d : Params k H} (hx : c.2 = d.2)
    (hh : ∀ j ∈ u, c.1 j = d.1 j) : slot u c = slot u d :=
  congrArg₂ (· + ·) hx (sum_congr rfl hh)

lemma pin_self (i : Fin k) (b : H) : pin i b i = b := if_pos rfl

lemma pin_ne {i j : Fin k} (h : j ≠ i) (b : H) : pin i b j = 0 := if_neg h

lemma pin_add (i : Fin k) (a b : H) : pin i (a+b) = pin i a + pin i b := by
  ext j
  by_cases h : j = i <;> simp [pin,h]

lemma mask_insert {i : Fin k} {u : Word k} (hi : i ∉ u) (h : Steps k H) :
    mask (insert i u) h = mask u h + pin i (h i) := by
  ext j
  by_cases hj : j = i <;> simp [mask,pin,hj,hi]

lemma signed_insert {i : Fin k} {s : Word k} (hi : i ∉ s) (f : Word k → A) :
    signed (insert i s) f = signed s f - signed s (fun u => f (insert i u)) := by
  unfold signed
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro u hu
  have h : i ∉ u := fun e => hi (mem_powerset.mp hu e)
  rw [card_insert_of_notMem h, pow_succ, mul_neg_one, neg_smul]

lemma signed_congr {s : Word k} {f g : Word k → A} (h : ∀ u ⊆ s, f u = g u) :
    signed s f = signed s g :=
  sum_congr rfl fun u hu => congrArg _ (h u (mem_powerset.mp hu))

lemma signed_sub (s : Word k) (f g : Word k → A) :
    signed s (fun u => f u - g u) = signed s f - signed s g := by
  simp only [signed, smul_sub, sum_sub_distrib]

lemma signed_full (f : Word k → A) : signed univ f = alt f := by
  rw [signed,powerset_univ]; rfl

lemma move_insert {i : Fin k} {u : Word k} (hi : i ∉ u) (c : Params k H) (t : Steps k H) :
    move (insert i u) c t = move u (c.1, c.2 + c.1 i) (t - pin i (c.1 i)) := by
  rw [move,mask_insert hi,slot_insert hi,move,slot_eq,slot_eq]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

lemma predict_insert {i : Fin k} {s : Word k} (hi : i ∉ s) (r : Params k H → A)
    (c : Params k H) (t : Steps k H) :
    predict (insert i s) r c t =
      predict s r c t - predict s r (c.1,c.2 + c.1 i) (t - pin i (c.1 i)) := by
  unfold predict
  rw [signed_insert hi]
  exact congrArg (_ - ·) (signed_congr fun _ hu => congrArg r
    (move_insert (fun e => hi (hu e)) c t))

lemma predict_congr (s : Word k) (r : Params k H → A) {c d : Params k H} (t : Steps k H)
    (hx : c.2 = d.2) (hh : ∀ j ∈ s, c.1 j = d.1 j) :
    predict s r c t = predict s r d t := by
  apply signed_congr
  intro u hu
  apply congrArg r
  have hm : mask u c.1 = mask u d.1 := by
    ext j
    by_cases hj : j ∈ u
    · simp [mask,hj,hh j (hu hj)]
    · simp [mask,hj]
  rw [move,move,hm,slot_congr u hx (fun j hj => hh j (hu hj))]

lemma predict_grow (s : Word k) (r : Params k H → A) (i : Fin k)
    (c : Params k H) (b : H) (t : Steps k H) :
    predict s r (grow i c b) t = predict s r c t +
      if i ∈ s then predict s r (tail i c b) (t - pin i (c.1 i)) else 0 := by
  have h₁ (d : Word k) (hi : i ∉ d) (u : Steps k H) (x : H) :
      predict d r (c.1 + pin i b,x) u = predict d r (c.1,x) u := by
    apply predict_congr _ _ _
    · rfl
    intro j hj
    simp only [Pi.add_apply, pin_ne (show j ≠ i from fun e => hi (e ▸ hj)), add_zero]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    obtain ⟨d,hd,rfl⟩ : ∃ d, i ∉ d ∧ s = insert i d :=
      ⟨s.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
    have h₂ (u : Steps k H) (x : H) :
        predict d r (Function.update c.1 i b,x) u = predict d r (c.1,x) u := by
      apply predict_congr _ _ _
      · rfl
      intro j hj
      exact Function.update_of_ne (show j ≠ i from fun e => hd (e ▸ hj)) _ _
    rw [predict_insert hd,predict_insert hd,predict_insert hd]
    simp only [grow,tail,Pi.add_apply,pin_self,Function.update_self,h₁ d hd,h₂,pin_add,
      add_assoc,sub_sub]
    abel
  · rw [if_neg hi,add_zero]
    exact h₁ s hi t c.2

lemma diff_split (s : Word k) (f : H → A) (i : Fin k) (c : Params k H) (b : H) :
    Split s (diff s f) i c b := by
  have he (d : Params k H) (t : Steps k H) :
      predict s (fun y : Params k H => f y.2) d t = diff s f d := rfl
  simpa only [he,Split] using predict_grow s (fun y : Params k H => f y.2) i c b 0

end Cyclic.Orders.Moments
end
