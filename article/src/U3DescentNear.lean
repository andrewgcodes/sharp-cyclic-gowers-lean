import U3DescentLine

/-! Small displacements control horizontal coordinates away from a
cut and control the central coordinate modulo one on the same chart. -/
noncomputable section
namespace Cyclic.U3.Guess
open Finset
set_option autoImplicit false

def Near (r x y : ℝ) : Prop := ∃ k : ℤ, |y - x - k| ≤ r

namespace Near

variable {x y z t r s : ℝ}

lemma of_abs (h : |y-x| ≤ r) : Near r x y := ⟨0,by simpa using h⟩

lemma mono (h : Near r x y) (hrs : r ≤ s) : Near s x y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans hrs⟩

lemma add (h : Near r x y) (h' : Near s z t) : Near (r+s) (x+z) (y+t) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b,?_⟩
  rw [Int.cast_add,show y+t-(x+z)-(a+b:ℝ)=y-x-a+(t-z-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma sub (h : Near r x y) (h' : Near s z t) : Near (r+s) (x-z) (y-t) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show y-t-(x-z)-(a-b:ℝ)=y-x-a-(t-z-b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma times (h : Near r x y) (n : ℤ) :
    Near (|(n:ℝ)| * r) ((n:ℝ)*x) ((n:ℝ)*y) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨n*a,?_⟩
  rw [Int.cast_mul,← mul_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma sum {d : ℕ} {f g : Fin d → ℝ} (h : ∀ i, Near r (f i) (g i)) :
    Near (d*r) (∑ i, f i) (∑ i, g i) := by
  unfold Near at h
  choose k hk using h
  refine ⟨∑ i, k i,?_⟩
  rw [Int.cast_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hk i)

lemma phase (h : Near r x y) : ‖Gowers.e x - Gowers.e y‖ ≤ 8*r := by
  obtain ⟨k,hk⟩ := h
  rw [norm_sub_rev,← Gowers.e_int x k]
  apply (phase_lip _ _).trans
  rw [← sub_sub]
  exact mul_le_mul_of_nonneg_left hk (by norm_num)

end Near

variable {m : ℕ} {b x y : H m}

lemma match_s (h : (b*x).EquivMod y) (i : Fin m)
    (hsmall : |y.s i-x.s i| + ‖b‖ < 1) : y.s i = (b*x).s i := by
  obtain ⟨k,hk⟩ := h.s i
  have h' : |(k:ℝ)| < 1 := by
    rw [← hk,H.mul_s,Pi.add_apply,add_comm (b.s i),← sub_sub]
    exact (abs_sub _ _).trans_lt ((add_le_add le_rfl (b.abs_s i)).trans_lt hsmall)
  have hk0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h' : |k| < 1)
  rw [hk0,Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

lemma close_s (h : (b*x).EquivMod y) (i : Fin m) (hb : ‖b‖ < 1/16)
    (hi : |y.s i-x.s i| ≤ 7/8) : |y.s i-x.s i| ≤ ‖b‖ := by
  rw [match_s h i (by linarith),H.mul_s,Pi.add_apply,add_sub_cancel_right]
  exact b.abs_s _

lemma close_t (h : (b*x).EquivMod y) (i : Fin m) : Near ‖b‖ (x.t i) (y.t i) := by
  obtain ⟨k,hk⟩ := h.t i
  refine ⟨k,?_⟩
  rw [← hk,H.mul_t,Pi.add_apply,show y.t i-x.t i-(y.t i-(b.t i+x.t i)) = b.t i by ring]
  exact b.abs_t _

lemma close_z (h : (b*x).EquivMod y) (i : Fin m) (hb : ‖b‖ < 1/16)
    (hi : |y.s i-x.s i| ≤ 2*‖b‖) (hx : |x.s i| ≤ 2) :
    Near (3*‖b‖) (x.z i) (y.z i) := by
  have hs := match_s h i (by linarith)
  obtain ⟨k,hk⟩ := h.z i
  rw [hs,sub_self,mul_zero,sub_zero] at hk
  refine ⟨k,?_⟩
  rw [← hk,H.mul_z,Pi.add_apply,Pi.add_apply,Pi.mul_apply,
    show y.z i-x.z i-(y.z i-(b.z i+x.z i+b.t i*x.s i)) = b.z i+b.t i*x.s i by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [b.abs_z i,mul_le_mul (b.abs_t i) hx (abs_nonneg _) b.nonneg]

#print axioms Near.phase
#print axioms close_z

end Cyclic.U3.Guess
