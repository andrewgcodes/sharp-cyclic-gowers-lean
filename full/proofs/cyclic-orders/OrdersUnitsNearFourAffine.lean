import OrdersUnitsNearFourHomDefs

/-! Additive maps modulo the integer grid have affine real cube
lifts. This applies simultaneously to all character and clock slots. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical
set_option autoImplicit false
variable {p n r s : ℕ} {H H' : Type} [AddCommGroup H] [AddCommGroup H']

lemma Lifts.affineLift [NeZero p] {f : ZMod p → Vec r} (hf : Lifts n f) : AffineLift f := by
  intro x y i
  obtain ⟨a,ha⟩ := hf.character i
  obtain ⟨b,hb⟩ := ha x
  obtain ⟨c,hc⟩ := ha y
  obtain ⟨d,hd⟩ := ha (x+y)
  have he : (((a*(x+y)).val:ℤ) : ZMod p) = (((a*x).val + ((a*y).val:ℤ):ℤ) : ZMod p) := by
    simp [mul_add]
  obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he
  have hm' : ((a*x).val:ℝ) + ((a*y).val:ℝ) - ((a*(x+y)).val:ℝ) = p*(m:ℝ) := by
    exact_mod_cast hm
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨b+c-d+m,?_⟩
  rw [Pi.sub_apply,Pi.add_apply,hb,hc,hd]
  push_cast
  have he' := (div_eq_iff hp).mpr (hm'.trans (mul_comm _ _))
  rw [sub_div,add_div] at he'
  linarith only [he']

namespace AffineLift
variable {f : H → Vec r}

lemma comp (hf : AffineLift f) (φ : H' →+ H) : AffineLift (fun x => f (φ x)) := by
  intro x y
  simp only [map_add]
  exact hf _ _

lemma append {g : H → Vec s} (hf : AffineLift f) (hg : AffineLift g) :
    AffineLift (fun x => Fin.append (f x) (g x)) := by
  intro x y i
  cases i using Fin.addCases with
  | left i =>
    simp only [Pi.add_apply,Pi.sub_apply,Fin.append_left]
    exact hf x y i
  | right i =>
    simp only [Pi.add_apply,Pi.sub_apply,Fin.append_right]
    exact hg x y i

lemma cons (hf : AffineLift f) {g : H → ℝ} (hg : ∀ x y, ∃ z : ℤ, g x + g y - g (x+y) = z) :
    AffineLift (fun x => Fin.cons (g x) (f x)) := by
  intro x y i
  cases i using Fin.cases with
  | zero => exact hg x y
  | succ i => exact hf x y i

lemma clock [NeZero p] (x y : ZMod p) :
    ∃ z : ℤ, (x.val:ℝ)/p + (y.val:ℝ)/p - ((x+y).val:ℝ)/p = z := by
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x+y).val:ℤ)
    ((x.val:ℤ)+y.val) p).mp (by simp)
  have hh : (x.val:ℝ) + y.val - (x+y).val = p*(a:ℝ) := by exact_mod_cast ha
  refine ⟨a,?_⟩
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← add_div,← sub_div,hh,mul_div_cancel_left₀ _ hp]

lemma cube (hf : AffineLift f) (j : ℕ) (x : H) (h : Fin j → H) :
    ∃ g : Nil.Vertex j → Vec r, (∀ i, Nil.BoolPoly 1 (fun u => g u i)) ∧
      ∀ u, Nil.integral (f (Nil.affine x h u) - g u) := by
  refine ⟨fun u => f x + ∑ a ∈ u, f (h a),?_,?_⟩
  · intro i
    have hs : Nil.BoolPoly 1 (fun t : Nil.Vertex j => ∑ a, f (h a) i * Nil.mono {a} t) :=
      (Coord.BoolPoly.grading j).sum (f := fun a t => f (h a) i * Nil.mono {a} t)
        (fun a _ => .term _ (by simp) _)
    simp only [Nil.mono,singleton_subset_iff,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter] at hs
    simp only [Pi.add_apply,Finset.sum_apply]
    exact (Coord.BoolPoly.const _).add hs
  intro u
  induction u using Finset.induction_on with
  | empty => simp [Nil.affine]
  | @insert i u hi ih =>
    have hh := ih.sub (hf (Nil.affine x h u) (h i))
    have he : Nil.affine x h (insert i u) = Nil.affine x h u + h i := by
      rw [Nil.affine,Nil.affine,sum_insert hi]; abel
    simp only [he,sum_insert hi]
    dsimp only at hh
    convert hh using 1
    abel

end AffineLift
#print axioms Lifts.affineLift
#print axioms AffineLift.cube
end Cyclic.Orders.NearFour
end
