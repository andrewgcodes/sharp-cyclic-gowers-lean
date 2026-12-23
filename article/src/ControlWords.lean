import ControlCollect

/-! Bounds for the evaluations needed by the cubic polarization identity. -/
noncomputable section
namespace Cyclic.Control
open Coord
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma pair_order {i j : Fin d} (hij : i ≤ j) :
    G.mul (e i) (e j) = e i + e j := by
  apply G.ordered
  intro a b ha hb
  exact (axis_support ha).le.trans (hij.trans (axis_support hb).ge)

lemma err_order {i j : Fin d} (hij : i ≤ j) :
    err G (e i) (e j) = 0 := sub_eq_zero.mpr (pair_order G hij)

/-- Discrepancy of a word from its vector sum. -/
def word (i j k : Fin d) := G.mul (G.mul (e i) (e j)) (e k) - (e i + e j + e k)

lemma word_left (i j k : Fin d) :
    word G i j k =
      err G (e i + e j) (e k) + shift G (err G (e i) (e j)) k := by
  have he : G.mul (e i) (e j) = e i + e j + err G (e i) (e j) := by unfold err; abel
  rw [word, he, mul_shift G _ (err_high G _ _)]
  unfold err
  abel

lemma word_right (i j k : Fin d) :
    word G i j k =
      err G (e i) (e j + e k) + err G (e j) (e k) := by
  have he : G.mul (e j) (e k) = e j + e k + err G (e j) (e k) := by unfold err; abel
  rw [word, G.assoc, he, mul_add_high G _ _ (err_high G _ _)]
  unfold err
  abel

lemma word_order {i j k : Fin d} (hij : i ≤ j) (hjk : j ≤ k) :
    word G i j k = 0 := by
  rw [word, pair_order G hij, sub_eq_zero]
  apply G.ordered
  intro a b ha hb
  have hb' : b = k := axis_support hb
  subst b
  by_contra! h
  have hi : a ≠ i := (lt_of_le_of_lt (hij.trans hjk) h).ne'
  have hj : a ≠ j := (lt_of_le_of_lt hjk h).ne'
  exact ha (by simp [e,axis,hi,hj])

namespace Bound

variable {G} {D : ℝ} (B : Bound G D)
include B

lemma pair (i j : Fin d) : ‖err G (e i) (e j)‖ ≤ D ^ 7 := by
  have hD := B.nonneg
  rcases le_total i j with hij | hji
  · rw [err_order G hij, norm_zero]
    positivity
  let c := G.comm (e i) (e j)
  have hc : G.level 2 c := G.level_comm (G.level_one _) (G.level_one _)
  have he : G.mul c (e j) = e j + shift G c j := by unfold shift err; abel
  have h : G.mul (e i) (e j) = G.mul (G.mul c (e j)) (e i) := by
    rw [G.assoc]
    simp [c,Model.comm]
  have he' : err G (e i) (e j) = shift G (shift G c j) i := by
    rw [err, h, he, mul_shift G _ (shift_high G hc j), pair_order G hji]
    abel
  rw [he']
  calc
    _ ≤ D ^ 3 * ‖shift G c j‖ := B.norm_shift (shift_high G hc j) i
    _ ≤ D ^ 3 * (D ^ 3 * D) := mul_le_mul_of_nonneg_left
      ((B.norm_shift hc j).trans (mul_le_mul_of_nonneg_left (B.comm i j) (by positivity)))
      (by positivity)
    _ = D ^ 7 := by ring

lemma swap_left (i j k : Fin d) :
    ‖word G i j k‖ ≤ ‖word G j i k‖ + 2 * D ^ 10 := by
  have hD := B.nonneg
  have hs (a b : Fin d) : ‖shift G (err G (e a) (e b)) k‖ ≤ D ^ 10 := by
    calc
      _ ≤ D ^ 3 * ‖err G (e a) (e b)‖ := B.norm_shift (err_high G _ _) k
      _ ≤ D ^ 3 * D ^ 7 := mul_le_mul_of_nonneg_left (B.pair a b) (by positivity)
      _ = D ^ 10 := by ring
  apply (norm_le_norm_sub_add _ (word G j i k)).trans
  rw [add_comm _ ‖word G j i k‖]
  apply add_le_add_right
  rw [word_left G i j k, word_left G j i k, add_comm (e j) (e i), add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans (by linarith [hs i j,hs j i])

lemma swap_right (i j k : Fin d) :
    ‖word G i j k‖ ≤ ‖word G i k j‖ + 2 * D ^ 10 := by
  apply (norm_le_norm_sub_add _ (word G i k j)).trans
  rw [add_comm _ ‖word G i k j‖]
  apply add_le_add_right
  rw [word_right G i j k, word_right G i k j, add_comm (e k) (e j), add_sub_add_left_eq_sub]
  have hd := pow_le_pow_right₀ B.one (show 7 ≤ 10 by decide)
  exact (norm_sub_le _ _).trans (by linarith [B.pair j k,B.pair k j])

lemma triple (i j k : Fin d) : ‖word G i j k‖ ≤ D ^ 13 := by
  have hD := B.nonneg
  have hd : 6 * D ^ 10 ≤ D ^ 13 := by
    have h6 : 6 ≤ D ^ 3 := (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) B.two 3)
    calc
      _ ≤ D ^ 3 * D ^ 10 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  have h0 := pow_nonneg hD 10
  have hs (a b c : Fin d) (hab : a ≤ b) : ‖word G a b c‖ ≤ 4 * D ^ 10 := by
    rcases le_total b c with hbc | hcb
    · rw [word_order G hab hbc,norm_zero]
      positivity
    have he := B.swap_right a b c
    rcases le_total a c with hac | hca
    · rw [word_order G hac hcb,norm_zero] at he
      linarith
    have hf := B.swap_left a c b
    rw [word_order G hca hab,norm_zero] at hf
    linarith
  rcases le_total i j with hij | hji
  · linarith [hs i j k hij]
  linarith [B.swap_left i j k, hs j i k hji]

lemma left (i j k : Fin d) : ‖err G (e i + e j) (e k)‖ ≤ D ^ 13 := by
  have h (a b : Fin d) (hab : a ≤ b) : ‖err G (e a + e b) (e k)‖ ≤ D ^ 13 := by
    simpa only [word, pair_order G hab, err] using B.triple a b k
  rcases le_total i j with hij | hji
  · exact h i j hij
  rw [add_comm]
  exact h j i hji

lemma right (i j k : Fin d) : ‖err G (e i) (e j + e k)‖ ≤ D ^ 13 := by
  have h (a b : Fin d) (hab : a ≤ b) : ‖err G (e i) (e a + e b)‖ ≤ D ^ 13 := by
    simpa only [word_right,err_order G hab,add_zero] using B.triple i a b
  rcases le_total j k with hjk | hkj
  · exact h j k hjk
  rw [add_comm]
  exact h k j hkj

end Bound

#print axioms Bound.pair
#print axioms Bound.triple
#print axioms Bound.left
#print axioms Bound.right
end Cyclic.Control
