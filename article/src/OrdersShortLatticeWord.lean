import OrdersShortLatticeInverse

/-! Weighted rational polynomials for straightening the lattice. A
column may contribute only to coordinates of the same or a greater
weight. The division in the inverse algorithm is by a positive rational
constant fixed once for the column. -/
noncomputable section
namespace Cyclic.Orders.Nil.LatticeChart
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}
open Cyclic.Sharp.Balance (Word)

def WMap (G : LogGroup d) (p : Vec d → Vec d → Vec d) : Prop :=
  ∀ i, Word G.w (G.w i) (fun x y => p x y i)

namespace WMap
variable {p q : Vec d → Vec d → Vec d}

lemma zero : WMap G (fun _ _ => 0) := fun _ => Word.zero
lemma fst : WMap G (fun x _ => x) := Word.fst
lemma snd : WMap G (fun _ y => y) := Word.snd

lemma add (hp : WMap G p) (hq : WMap G q) :
    WMap G (fun x y => p x y + q x y) := fun i => (hp i).add (hq i)

lemma cross {f} (hf : Cross G.w n f) (hp : WMap G p) (hq : WMap G q) :
    Word G.w n (fun x y => f (p x y) (q x y)) := by
  induction hf with
  | zero => exact Word.zero
  | pair i j => exact (hp i).mul (hq j)
  | left i _ ih => exact (hp i).mul ih
  | right i _ ih => exact (hq i).mul ih
  | scale a _ ih => exact ih.scale a
  | add _ _ ih ig => exact ih.add ig
  | mono he _ ih => exact ih.mono he

lemma prod (hp : WMap G p) (hq : WMap G q) :
    WMap G (fun x y => G.mul (p x y) (q x y)) := by
  intro i
  simpa only [sub_add_cancel] using (cross (G.law i) hp hq).add ((hp i).add (hq i))

lemma axis_word {i : Fin d} {f} (hf : Word G.w (G.w i) f) :
    WMap G (fun x y => axis i (f x y)) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa only [axis_self] using hf
  simp only [axis,if_neg he]
  exact Word.zero

end WMap

namespace Frame
variable (F : Frame G L) {p q : Vec d → Vec d → Vec d}

lemma column_word (hp : WMap G p) (i : Fin d) :
    WMap G (fun x y => p x y i • F.col i) := by
  intro j
  simp only [Pi.smul_apply,smul_eq_mul]
  rcases lt_or_ge j i with hj|hj
  · simp only [F.lower i j hj,Pi.zero_apply,mul_zero]
    exact Word.zero
  obtain ⟨a,ha⟩ := F.col_rat i j
  simp only [ha,mul_comm _ (a:ℝ)]
  exact ((hp i).mono (G.sorted hj)).scale a

lemma encode_word (hp : WMap G p) : WMap G (fun x y => F.encode (p x y)) := by
  suffices ∀ k, WMap G (fun x y => F.collect (p x y) k) from this d
  intro k
  induction k with
  | zero => exact .zero
  | succ k ih =>
    by_cases hk : k < d
    · simp only [collect,dif_pos hk]
      exact ih.prod (F.column_word hp _)
    simpa only [collect,dif_neg hk] using ih

lemma update_word (hp : WMap G p) (hq : WMap G q) (i : Fin d) :
    WMap G (fun x y => F.update (p x y) (q x y) i) := by
  apply hq.add
  apply WMap.axis_word
  obtain ⟨a,ha⟩ := F.col_rat i i
  simpa only [ha,Rat.cast_inv] using ((hp i).sub (F.encode_word hq i)).scale a⁻¹

lemma decode_word (hp : WMap G p) : WMap G (fun x y => F.decode (p x y)) := by
  suffices ∀ k, WMap G (fun x y => F.iterate (p x y) k) from this d
  intro k
  induction k with
  | zero => exact .zero
  | succ k ih =>
    by_cases hk : k < d
    · simp only [iterate,dif_pos hk]
      exact F.update_word hp ih _
    simpa only [iterate,dif_neg hk] using ih

private def smoothGrade (d : ℕ) : Grading (Vec d) where
  deg _ f := ContDiff ℝ ∞ f
  const _ := contDiff_const
  mono _ hf := hf
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

lemma smooth_word {f : Vec d → Vec d → Vec d} (hw : WMap G f) :
    ContDiff ℝ ∞ (fun x => f x x) := by
  have hh (i : Fin d) : (smoothGrade d).deg (G.w i) (fun x => x i) :=
    contDiff_apply ℝ ℝ (n := ∞) i
  exact contDiff_pi.mpr fun i => (hw i).grading (smoothGrade d) (x := id) (y := id) hh hh

lemma encode_smooth : ContDiff ℝ ∞ F.encode := smooth_word (f := fun x _ => F.encode x) (F.encode_word .fst)
lemma decode_smooth : ContDiff ℝ ∞ F.decode := smooth_word (f := fun x _ => F.decode x) (F.decode_word .fst)

#print axioms encode_word
#print axioms decode_word
#print axioms encode_smooth
#print axioms decode_smooth
end Frame
end Cyclic.Orders.Nil.LatticeChart
end
