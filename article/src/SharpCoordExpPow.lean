import CoordLift
import CoordBracket
import SharpControlSparseRoot
import Mathlib.Tactic.IntervalCases

/-! The coordinates of powers are cubic by the alternating cube identities.
The coefficient of the linear term is the logarithm. -/
noncomputable section
namespace Cyclic.Coord.Model
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def log (x : Vec d) : Vec d :=
  (3 : ℝ) • x - (3/2 : ℝ) • G.pow x 2 + (1/3 : ℝ) • G.pow x 3

def powerQuad (x : Vec d) : Vec d :=
  (-5/2 : ℝ) • x + (2 : ℝ) • G.pow x 2 - (1/2 : ℝ) • G.pow x 3

def powerCubic (x : Vec d) : Vec d :=
  (1/2 : ℝ) • x - (1/2 : ℝ) • G.pow x 2 + (1/6 : ℝ) • G.pow x 3

def powerReal (x : Vec d) (t : ℝ) : Vec d :=
  t • G.log x + t^2 • G.powerQuad x + t^3 • G.powerCubic x

private lemma powerReal_bool (x : Vec d) (i : Fin d) (n : ℕ) :
    BoolPoly 3 (fun u : Vertex n => G.powerReal x u.card i) := by
  have h : BoolPoly 1 (fun u : Vertex n => (u.card : ℝ)) := by
    simpa [affine] using BoolPoly.affine_poly 0 (fun _ : Fin n => (1:ℤ))
  have h2 : BoolPoly 2 (fun u : Vertex n => (u.card : ℝ)^2) := (BoolPoly.grading n).pow h 2
  have h3 : BoolPoly 3 (fun u : Vertex n => (u.card : ℝ)^3) := (BoolPoly.grading n).pow h 3
  simp only [powerReal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [mul_comm (G.log x i),mul_comm (G.powerQuad x i),mul_comm (G.powerCubic x i)]
    using (((h.weak (show 1 ≤ 3 by decide)).scale (G.log x i)).add
      ((h2.weak (show 2 ≤ 3 by decide)).scale (G.powerQuad x i))).add (h3.scale (G.powerCubic x i))

private lemma powerReal_small (x : Vec d) (n : ℕ) (hn : n ≤ 3) :
    G.powerReal x n = G.pow x n := by
  funext i
  interval_cases n <;>
    simp only [powerReal,log,powerQuad,powerCubic,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,pow_zero,pow_one,Pi.zero_apply] <;> ring

theorem powerReal_nat (x : Vec d) (n : ℕ) : G.powerReal x n = G.pow x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 3
    · exact G.powerReal_small x n h
    have hc : G.Cube (fun u : Vertex n => G.pow x u.card) := by
      simpa only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
        G.cube_power_sum x (fun _ : Fin n => 1) univ
    funext i
    have ht := ((G.powerReal_bool x i n).sub ((hc.boolPoly i).weak (G.degree i))).alternating
      (not_le.mp h)
    have e : ∑ t : Vertex n, (-1:ℝ)^(n+t.card) *
        (G.powerReal x t.card i - G.pow x t.card i) =
        (-1:ℝ)^(n+n) * (G.powerReal x n i - G.pow x n i) := by
      rw [sum_eq_single (univ : Vertex n)]
      · simp
      · intro t _ ht
        have hl : t.card < n := by simpa using card_lt_card (ssubset_univ_iff.mpr ht)
        simp [ih t.card hl]
      · simp
    exact sub_eq_zero.mp ((mul_eq_zero.mp (e.symm.trans ht)).resolve_left (by positivity))

theorem log_pow (x : Vec d) (n : ℕ) : G.log (G.pow x n) = (n:ℝ) • G.log x := by
  unfold log at *
  rw [← G.pow_mul,← G.pow_mul,← G.powerReal_nat x (n*2),← G.powerReal_nat x (n*3),
    ← G.powerReal_nat x n]
  funext i
  simp only [powerReal,log,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  ring

#print axioms powerReal_nat
#print axioms log_pow
end Cyclic.Coord.Model
