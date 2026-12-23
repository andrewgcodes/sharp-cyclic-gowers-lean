import OrdersShortRawDefs

/-! Rational weighted expressions for both changes of coordinates.
The input weights are arbitrary, so these lemmas are also substitution
rules for other models. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}
open Cyclic.Sharp.Balance (Word)
variable {e : ℕ} (R : Raw d) {v : Fin e → ℕ}

def WMap (v : Fin e → ℕ) (p : Vec e → Vec e → Vec d) : Prop :=
  ∀ i, Word v (R.w i) (fun x y => p x y i)

namespace WMap
variable {R} {p q : Vec e → Vec e → Vec d}

lemma zero : R.WMap v (fun _ _ => 0) := fun _ => Word.zero
lemma fst : R.WMap R.w (fun x _ => x) := Word.fst
lemma snd : R.WMap R.w (fun _ y => y) := Word.snd

lemma add (hp : R.WMap v p) (hq : R.WMap v q) :
    R.WMap v (fun x y => p x y + q x y) := fun i => (hp i).add (hq i)

lemma sub (hp : R.WMap v p) (hq : R.WMap v q) :
    R.WMap v (fun x y => p x y - q x y) := fun i => (hp i).sub (hq i)

lemma cross {f} (hf : Cross R.w k f) (hp : R.WMap v p) (hq : R.WMap v q) :
    Word v k (fun x y => f (p x y) (q x y)) := by
  induction hf with
  | zero => exact Word.zero
  | pair i j => exact (hp i).mul (hq j)
  | left i _ ih => exact (hp i).mul ih
  | right i _ ih => exact (hq i).mul ih
  | scale a _ ih => exact ih.scale a
  | add _ _ ih ig => exact ih.add ig
  | mono he _ ih => exact ih.mono he

lemma prod (hp : R.WMap v p) (hq : R.WMap v q) :
    R.WMap v (fun x y => R.mul (p x y) (q x y)) := by
  intro i
  simpa only [sub_add_cancel] using (cross (R.law i) hp hq).add ((hp i).add (hq i))

lemma single (hp : R.WMap v p) (i : Fin d) :
    R.WMap v (fun x y => axis i (p x y i)) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa only [axis_self] using hp i
  simp only [axis,if_neg he]
  exact Word.zero

end WMap

lemma encode_word {p : Vec e → Vec e → Vec d} (hp : R.WMap v p) :
    R.WMap v (fun x y => R.encode (p x y)) := by
  suffices ∀ n, R.WMap v (fun x y => R.collect (p x y) n) from this d
  intro n
  induction n with
  | zero => exact .zero
  | succ n ih =>
    by_cases h : n < d
    · simp only [collect,dif_pos h]
      exact ih.prod (hp.single _)
    simpa only [collect,dif_neg h] using ih

lemma decode_word {p : Vec e → Vec e → Vec d} (hp : R.WMap v p) :
    R.WMap v (fun x y => R.decode (p x y)) := by
  suffices ∀ n, R.WMap v (fun x y => R.iterate (p x y) n) from this R.step
  intro n
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.add (hp.sub (R.encode_word ih))

lemma op_word : R.WMap R.w R.op :=
  R.decode_word ((R.encode_word .fst).prod (R.encode_word .snd))

lemma encode_deg {X : Type} (D : Grading X) {p : X → Vec d}
    (hp : ∀ i, D.deg (R.w i) (fun x => p x i)) (i : Fin d) :
    D.deg (R.w i) (fun x => R.encode (p x) i) :=
  (R.encode_word .fst i).grading D (x := p) (y := p) hp hp

lemma decode_deg {X : Type} (D : Grading X) {p : X → Vec d}
    (hp : ∀ i, D.deg (R.w i) (fun x => p x i)) (i : Fin d) :
    D.deg (R.w i) (fun x => R.decode (p x) i) :=
  (R.decode_word .fst i).grading D (x := p) (y := p) hp hp

private def smoothGrading (d : ℕ) : Grading (Vec d) where
  deg _ f := ContDiff ℝ ∞ f
  const _ := contDiff_const
  mono _ hf := hf
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

theorem encode_smooth : ContDiff ℝ ∞ R.encode :=
  contDiff_pi.mpr (R.encode_deg (smoothGrading d) (p := id)
    (fun i => contDiff_apply ℝ ℝ (n := ∞) i))

theorem decode_smooth : ContDiff ℝ ∞ R.decode :=
  contDiff_pi.mpr (R.decode_deg (smoothGrading d) (p := id)
    (fun i => contDiff_apply ℝ ℝ (n := ∞) i))

theorem encode_continuous : Continuous R.encode := R.encode_smooth.continuous
theorem decode_continuous : Continuous R.decode := R.decode_smooth.continuous

#print axioms op_word
#print axioms encode_smooth
#print axioms decode_smooth
end Cyclic.Orders.Nil.Raw
end
