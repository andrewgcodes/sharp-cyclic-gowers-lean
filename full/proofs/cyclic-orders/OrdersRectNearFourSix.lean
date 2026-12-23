import OrdersRectNearFourCover
import OrdersRectNearFourIntegral
import OrdersRectNearFourPalette
import OrdersRectNearFourBoxes

/-! The six-list estimate. All three live words and the arbitrary
reference word are compared to one and the same word in a fibre
of the untagged difference. No reference tag condition is imposed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Drop (Trio total)
open Denom.Exact
open Formal
set_option autoImplicit false

variable {p r n l e d u v m : ℕ} [Fact (Nat.Prime p)]
  {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
  (P : Palette u F) (D : Private v F) (S : FirstTest n l e d F Y)

def privateCols (a : ZMod p) (i : Fin v) := D.U a (Pi.single i 1)
def threeCols (t : Trio (ZMod p)) :=
  Fin.append (Fin.append (privateCols D t.1) (privateCols D t.2.1)) (privateCols D t.2.2)

def sixCols (ref : ZMod p → Trio (ZMod p)) (t : Trio (ZMod p)) :=
  Fin.append (threeCols D t) (threeCols D (ref (total t)))

def pay (F : ZMod p → ZMod p → ℝ) (t : Trio (ZMod p)) (i j k : Formal (ZMod p)) :=
  i.eval (F t.1) + j.eval (F t.2.1) + k.eval (F t.2.2)

lemma untag {a : ZMod p} {w : Formal (ZMod p)} (hw : w.Valid (D.tag a)) :
    w.eval (F a) = w.eval (raw D a) := by
  rw [raw_eq,eval_sub_fun,hw.eval_eq_zero _ (fun _ _ h => h),sub_zero]

include S in
lemma horizontal_eq {i w : Formal (ZMod p)} (h : i.eval Y = w.eval Y) :
    i.eval id = w.eval id := by
  apply sub_eq_zero.mp
  rw [← eval_sub]
  exact S.clock _ (by rw [eval_sub,h,sub_self])

lemma length_diff {X : Type} [Fintype X] {w R : Formal X}
    (hw : w.length ≤ 2^m) (hr : R.length ≤ 2^(10*n+1)) :
    (w-R).length ≤ 2^(m+10*n+2) := by
  have a : 2^m ≤ (2:ℕ)^(m+10*n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^(10*n+1) ≤ (2:ℕ)^(m+10*n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine (length_sub _ _).trans ((Nat.add_le_add (hw.trans a) (hr.trans b)).trans_eq ?_)
  rw [←mul_two,←pow_succ]

lemma one_box (hv : v ≤ n) (a : ZMod p) {R w : Formal (ZMod p)}
    (hr : R.length ≤ 2^(10*n+1)) (hw : w.length ≤ 2^m) (he : w.eval id = R.eval id) :
    IBox (m+11*n+3) (privateCols D a) ((w-R).eval (raw D a)) := by
  have hh : (w-R).eval id = 0 := by rw [eval_sub,he,sub_self]
  exact (horizontal_box (D.lifts a) (length_diff hw hr) hh (D.U a)).mono (by omega)

lemma three_box (hv : v ≤ n) (t : Trio (ZMod p)) {R i j k : Formal (ZMod p)}
    (hr : R.length ≤ 2^(10*n+1))
    (hi : i.length ≤ 2^m) (hj : j.length ≤ 2^m) (hk : k.length ≤ 2^m)
    (ei : i.eval id = R.eval id) (ej : j.eval id = R.eval id) (ek : k.eval id = R.eval id) :
    IBox (m+11*n+3) (threeCols D t) (pay (raw D) t (i-R) (j-R) (k-R)) :=
  ((one_box D hv _ hr hi ei).append (one_box D hv _ hr hj ej)).append
    (one_box D hv _ hr hk ek)

lemma six (hu : u ≤ n) (hv : v ≤ n) (hp : 2^(10*n+1) ≤ p)
    (ref : ZMod p → Trio (ZMod p)) (t : Trio (ZMod p))
    (hc : color P (ref (total t)) = color P t)
    (hs : total (ref (total t)) = total t)
    {i j k w : Formal (ZMod p)}
    (vi : i.Valid (D.tag t.1)) (vj : j.Valid (D.tag t.2.1)) (vk : k.Valid (D.tag t.2.2))
    (hi : i.length ≤ 2^m) (hj : j.length ≤ 2^m) (hk : k.length ≤ 2^m) (hw : w.length ≤ 2^m)
    (ei : i.eval id = w.eval id) (ej : j.eval id = w.eval id) (ek : k.eval id = w.eval id) :
    IBox (m+11*n+3) (sixCols D ref t)
      (pay F t i j k - w.eval (triple (raw D) (ref (total t)))) := by
  let a := ref (total t)
  have hsmall := raw_small P D hc.symm hs.symm hu hv
  obtain ⟨R,hR,hhor,hzero⟩ := fibre_cover hsmall hp (w.eval id)
  have h₁ := three_box D hv t hR hi hj hk
    (ei.trans hhor.symm) (ej.trans hhor.symm) (ek.trans hhor.symm)
  have h₂ := three_box D hv a hR hw hw hw hhor.symm hhor.symm hhor.symm
  have h := h₁.append (box_neg h₂)
  have hzero' : R.eval (triple (raw D) t) = R.eval (triple (raw D) a) := by
    rw [←sub_eq_zero,←eval_sub_fun]
    exact hzero
  have calc_pay (b : Trio (ZMod p)) (i j k : Formal (ZMod p)) :
      pay (raw D) b (i-R) (j-R) (k-R) =
        pay (raw D) b i j k - R.eval (triple (raw D) b) := by
    simp only [pay,triple,eval_sub,eval_add_fun]
    abel
  have same : pay (raw D) a w w w = w.eval (triple (raw D) a) := by
    simp only [pay,triple,eval_add_fun]
  rw [calc_pay,calc_pay,same,hzero',← sub_eq_add_neg,sub_sub_sub_cancel_right] at h
  rw [pay,untag D vi,untag D vj,untag D vk]
  exact h

#print axioms six
end Cyclic.Orders.NearFour.Three
end
