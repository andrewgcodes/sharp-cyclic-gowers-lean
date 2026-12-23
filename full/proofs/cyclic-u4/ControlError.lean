import ControlWords
import ControlForms

/-! A Lipschitz bound for the cross term on every box of radius at least one. -/
noncomputable section
namespace Cyclic.Control
open Coord
set_option autoImplicit false
variable {d : ℕ} {A D R δ : ℝ} {G : Model d} {x y x' y' : Vec d}

structure Samples (f : Fn d) (A : ℝ) : Prop where
  pair : ∀ i j, ‖f (e i) (e j)‖ ≤ A
  left : ∀ i j k, ‖f (e i + e j) (e k)‖ ≤ A
  right : ∀ i j k, ‖f (e i) (e j + e k)‖ ≤ A

namespace Samples
variable {f : Fn d} (h : Samples f A)
include h

lemma coeffL (i j k : Fin d) : ‖polarL f (e i) (e j) (e k)‖ ≤ 3 * A := by
  rw [polarL,norm_div,Real.norm_eq_abs (2 : ℝ),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := norm_sub_le_of_le (norm_sub_le_of_le (h.left i j k) (h.pair i k)) (h.pair j k)
  linarith [(norm_nonneg _).trans (h.pair j k)]

lemma coeffR (i j k : Fin d) : ‖polarR f (e i) (e j) (e k)‖ ≤ 3 * A := by
  rw [polarR,norm_div,Real.norm_eq_abs (2 : ℝ),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := norm_sub_le_of_le (norm_sub_le_of_le (h.right i j k) (h.pair i j)) (h.pair i k)
  linarith [(norm_nonneg _).trans (h.pair i k)]

lemma coeffQ (i j : Fin d) : ‖quad f (e i) (e j)‖ ≤ 7 * A := by
  unfold quad
  exact (norm_sub_le_of_le (norm_sub_le_of_le (h.pair i j) (h.coeffL i i j))
    (h.coeffR i j j)).trans (by linarith)

lemma diff (hf : Shape f) (hA : 0 ≤ A) (hd : (d : ℝ) ≤ D) (hD : 1 ≤ D)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hy' : ‖y'‖ ≤ R)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) :
    ‖f x y - f x' y'‖ ≤ 8 * (D^3 * (7 * A) * R^2 * δ) := by
  have hD0 := zero_le_one.trans hD
  have hA' : 0 ≤ 7 * A := by positivity
  have ha : 3 * A ≤ 7 * A := by linarith
  have hq : Bi.Estimate (quad f) (D^3 * (7 * A)) := hf.q.estimate hd hD hA' h.coeffQ
  have hl : Tri.Estimate (polarL f) (D^3 * (7 * A)) := hf.l.estimate hd hA' (fun i j k => (h.coeffL i j k).trans ha)
  have hr : Tri.Estimate (polarR f) (D^3 * (7 * A)) := hf.r.estimate hd hA' (fun i j k => (h.coeffR i j k).trans ha)
  have b := hf.q.diff hq (by positivity) hR hx' hy dx dy
  have l := hf.l.diff hl hx' hx hx' hy dx dx dy
  have r := hf.r.diff hr hx' hy hy' hy dx dy dy
  rw [reassemble f x y, reassemble f x' y',add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le_of_le (norm_add_le_of_le b l) r).trans (by linarith)

end Samples

lemma bump (hD : 2 ≤ D) (n : ℕ) : 2 * D ^ n ≤ D ^ (n+1) := by
  have h0 : 0 ≤ D := by linarith
  rw [pow_succ, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hD (by positivity)

namespace Bound
variable (B : Bound G D)
include B

lemma samples (l : Fin d) : Samples (fun x y => err G x y l) (D ^ 13) := by
  constructor
  · intro i j
    exact (norm_le_pi_norm _ l).trans
      ((B.pair i j).trans (pow_le_pow_right₀ B.one (by decide : 7 ≤ 13)))
  · intro i j k
    exact (norm_le_pi_norm _ l).trans (B.left i j k)
  · intro i j k
    exact (norm_le_pi_norm _ l).trans (B.right i j k)

lemma err_diff (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hx' : ‖x'‖ ≤ R)
    (hy' : ‖y'‖ ≤ R) (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) :
    ‖err G x y - err G x' y'‖ ≤ D^22 * R^2 * δ := by
  have hD := B.nonneg
  have hδ := (norm_nonneg _).trans dx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  have he := (B.samples i).diff (polarize G (err_law G i) (G.degree i)) (by positivity)
    B.dim B.one hR hx hy hx' hy' dx dy
  have hn : 56 ≤ D ^ 6 := (by norm_num : (56 : ℝ) ≤ 2 ^ 6).trans
    (pow_le_pow_left₀ (by norm_num) B.two 6)
  calc
    _ ≤ 8 * (D ^ 3 * (7 * D ^ 13) * R ^ 2 * δ) := he
    _ = 56 * (D ^ 16 * R ^ 2 * δ) := by ring
    _ ≤ D ^ 6 * (D ^ 16 * R ^ 2 * δ) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

end Bound

#print axioms Samples.diff
#print axioms Bound.err_diff
end Cyclic.Control
