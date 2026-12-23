import OrdersControlBasisLayer
import OrdersCoordLeadBasic

/-!
# A resonant row in arbitrary finite step

In the new coordinates the original character is an integer multiple
of a single coordinate. To see this, compare the ordered product with
its initial part strictly below the changed weight. That initial part
has the original coordinates, and hence pairs to zero.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical (pairing)
open Sharp.Balance (Word isolate)
open SliceBasis
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {L : Test G}

structure Adapted (L : Test G) where
  frame : BasisChange G
  i : Fin d
  weight : G.w i = L.k
  first : ∀ j, G.w j = L.k → i ≤ j
  fixed : ∀ j, G.w j ≠ L.k → frame.col j = axis j 1
  c : ℤ
  ne : c ≠ 0
  paired : ∀ x, pairing L.l (frame.B x) = c * x i

theorem Test.adapted (L : Test G) : Nonempty (Adapted L) := by
  let S := Finset.univ.filter fun i => G.w i = L.k
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp L.ne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      by_contra e
      exact hi (L.support i e)⟩⟩
  let i := S.min' hs
  have hi : G.w i = L.k := (Finset.mem_filter.mp (S.min'_mem hs)).2
  let j := (place G L.k).symm ⟨i,hi⟩
  obtain ⟨E,c,hc,hint,hpair⟩ := isolate _ L.row_ne j
  let F : BasisChange G :=
    ⟨SliceBasis.change G L.k E,SliceBasis.act_block G L.k E fun x => (hint x).mpr,
      SliceBasis.act_block G L.k E.symm fun x hx => (hint _).mp (by rwa [E.apply_symm_apply])⟩
  refine ⟨F,i,hi,fun b hb => Finset.min'_le S b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb⟩),SliceBasis.act_axis G L.k E,c,hc,fun x => ?_⟩
  rw [L.row_pair]
  change pairing _ (part G L.k (SliceBasis.act G L.k E x)) = _
  rw [SliceBasis.act_part,hpair,part_apply]
  simp [j]

lemma BasisChange.line_axis (F : BasisChange G) {i : Fin d} (h : F.col i = axis i 1) (t : ℝ) :
    F.line i t = axis i t := by
  apply G.log_injective
  rw [line,G.log_exp,h,G.log_axis,G.log_axis]
  funext j;simp [axis,mul_ite]

lemma BasisChange.encode_fixed (F : BasisChange G) (x : Vec d)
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

lemma leading (g : Cycle G p) : L.value g.path =
    A.c * lead (A.frame.model.w A.i) (A.frame.changeCycle g).path A.i := by
  rw [Test.value,pairing_lead,lead_apply]
  change _ = A.c * sLead (G.w A.i) (fun n => A.frame.decode (g.path n) A.i)
  rw [A.weight,← sLead_mul]
  exact congrArg (sLead L.k) (funext fun n => A.pair_decode _)

lemma cross_of_reduced
    (hr : Cross G.w (L.k-1) (fun x y => pairing L.l (G.mul x y) -
      (pairing L.l x + pairing L.l y))) :
    Cross G.w (L.k-1) (fun x y => A.frame.op x y A.i - (x A.i + y A.i)) := by
  have hp := Model.WMap.cross hr
    (p := fun x _ => A.frame.encode x) (q := fun _ y => A.frame.encode y)
    (A.frame.encode_word .fst) (A.frame.encode_word .snd)
  have hz : (A.c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr A.ne
  have hh := hp.scale ((A.c:ℚ)⁻¹)
  have he (x y : Vec d) :
      (A.c:ℝ)⁻¹ * (pairing L.l (G.mul (A.frame.encode x) (A.frame.encode y)) -
        (pairing L.l (A.frame.encode x) + pairing L.l (A.frame.encode y))) =
      A.frame.op x y A.i - (x A.i + y A.i) := by
    rw [← A.frame.encode_op,A.pair_encode,A.pair_encode,A.pair_encode,← mul_add,← mul_sub,
      inv_mul_cancel_left₀ hz]
  simp only [Rat.cast_inv,Rat.cast_intCast,he] at hh
  simpa only [A.frame.op_zero,A.frame.zero_op,Pi.zero_apply,add_zero,zero_add,
    sub_self,sub_zero] using hh.mixed

end Adapted

#print axioms Test.adapted
#print axioms Adapted.leading
#print axioms Adapted.cross_of_reduced
end Cyclic.Orders.Nil.Balance
