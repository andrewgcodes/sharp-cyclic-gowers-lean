import SharpControlAdapted
import SharpDenomBalanceCross

/-! On the changed layer, coordinates are exactly linear. The scalar
correction of the distinguished coordinate therefore has the reduced
degree supplied by commutator annihilation. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {L : Test G}

lemma axis_log (G : Model d) (i : Fin d) (a : ℝ) : G.log (axis i a) = axis i a := by
  funext j
  simp only [Model.log,Model.pow_succ,Model.pow_zero,G.zero_mul,G.mul_axis,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,axis]
  split <;> ring

lemma Frame.line_axis (F : Frame G) {i : Fin d} (h : F.col i = axis i 1) (t : ℝ) :
    F.line i t = axis i t := by
  apply G.log_injective
  rw [line,G.log_exp,h,axis_log,axis_log]
  funext j;simp [axis,mul_ite]

lemma Frame.encode_fixed (F : Frame G) (x : Vec d)
    (h : ∀ i, x i ≠ 0 → F.col i = axis i 1) : F.encode x = x := by
  have ht (m : ℕ) : F.chunk x m = trunc x m := by
    induction m with
    | zero => exact (trunc_zero x).symm
    | succ m ih =>
      by_cases hm : m < d
      · let i : Fin d := ⟨m,hm⟩
        have he : F.line i (x i) = axis i (x i) := by
          by_cases hi : x i = 0
          · rw [hi,F.line_zero]
            funext j; simp [axis]
          exact F.line_axis (h i hi) _
        rw [chunk,dif_pos hm,ih,he,G.ordered,trunc_succ _ _ hm]
        · congr 1
          funext j;simp [i,axis,mul_ite]
        intro j l hj hl
        rw [axis_support hl]
        by_contra! h'
        exact hj (if_neg (by change m < j.val at h';omega))
      rw [chunk,dif_neg hm,ih,trunc_over x m (by omega),trunc_over x (m+1) (by omega)]
  exact (ht d).trans (trunc_all x)

namespace Adapted
variable (A : Adapted L)

lemma pair_encode (x : Vec d) : pairing L.l (A.frame.encode x) = A.c * x A.i := by
  let y := fun i => if G.w i < L.k then x i else 0
  have hl : G.Agree L.k x y := fun i hi => (if_pos hi).symm
  have hv : A.frame.encode y = y :=
    A.frame.encode_fixed y (fun i hi => A.fixed i (by by_contra he;simp [y,he] at hi))
  have hp : pairing L.l (A.frame.encode x) =
      pairing L.l (A.frame.B (x - y)) := by
    change (∑ i, (L.l i : ℝ) * _) = ∑ i, (L.l i : ℝ) * _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : G.w i = L.k
    · rw [← A.frame.encode_diff hl i hi.le,hv,show y i = 0 by simp [y,hi],sub_zero]
    simp [L.support i hi]
  rw [hp,A.paired,Pi.sub_apply,show y A.i = 0 by simp [y,A.weight],sub_zero]

lemma pair_decode (x : Vec d) : pairing L.l x = A.c * A.frame.decode x A.i := by
  simpa only [A.frame.encode_decode] using A.pair_encode (A.frame.decode x)

lemma cross :
    Cross G.w (L.k-1) (fun x y => A.frame.op x y A.i - (x A.i + y A.i)) := by
  have hp := Word.apply_cross L.cross (x := fun x _ => A.frame.encode x)
    (y := fun _ y => A.frame.encode y) (A.frame.encode_word .fst) (A.frame.encode_word .snd)
  have hz : (A.c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr A.ne
  have hh := hp.scale ((A.c:ℚ)⁻¹)
  have he (x y : Vec d) :
      (A.c:ℝ)⁻¹ * pairing L.l
        (G.mul (A.frame.encode x) (A.frame.encode y) - A.frame.encode x - A.frame.encode y) =
      A.frame.op x y A.i - (x A.i + y A.i) := by
    rw [map_sub,map_sub,A.pair_encode,A.pair_encode,← A.frame.encode_op,A.pair_encode]
    field_simp
    ring
  simp only [Rat.cast_inv,Rat.cast_intCast,he] at hh
  simpa only [A.frame.op_zero,A.frame.zero_op,Pi.zero_apply,add_zero,zero_add,
    sub_self,sub_zero] using hh.mixed

#print axioms pair_encode
#print axioms cross
end Adapted
end Cyclic.Sharp.Balance
