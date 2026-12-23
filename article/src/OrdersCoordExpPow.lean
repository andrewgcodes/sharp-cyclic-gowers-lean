import OrdersCoordBracket
import CoordLift
import Mathlib.LinearAlgebra.Lagrange

/-! Powers at arbitrary step. We interpolate at the natural numbers
through step+1. The extra node keeps the linear polynomial exact even
at step zero. Alternation on cubes gives equality at every natural number. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open _root_.Polynomial

def logWeight (n : ℕ) : ℝ :=
  (derivative (Lagrange.basis (range (G.step+2)) (Nat.cast : ℕ → ℝ) n)).eval 0

def log (x : Vec d) : Vec d :=
  ∑ n ∈ range (G.step+2), G.logWeight n • G.pow x n

def powerPoly (x : Vec d) (i : Fin d) : _root_.Polynomial ℝ :=
  Lagrange.interpolate (range (G.step+2)) (Nat.cast : ℕ → ℝ) (fun n => G.pow x n i)

def powerReal (x : Vec d) (t : ℝ) : Vec d := fun i => (G.powerPoly x i).eval t

lemma logWeight_sum : ∑ n ∈ range (G.step+2), G.logWeight n * (n:ℝ) = 1 := by
  have hx : (X : _root_.Polynomial ℝ) =
      Lagrange.interpolate (range (G.step+2)) (Nat.cast : ℕ → ℝ) (Nat.cast : ℕ → ℝ) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ Nat.cast_injective.injOn
    · rw [degree_X,card_range]
      exact_mod_cast (show 1 < G.step+2 by omega)
    · exact fun _ _ => eval_X
  have h := congrArg (fun p : _root_.Polynomial ℝ => (derivative p).eval 0) hx
  simp only [derivative_X,eval_one,Lagrange.interpolate_apply,map_sum,derivative_C_mul,
    eval_finsetSum,eval_mul,eval_C] at h
  rw [h]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma log_eval (x : Vec d) (i : Fin d) :
    G.log x i = (derivative (G.powerPoly x i)).eval 0 := by
  simp only [log,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powerPoly,Lagrange.interpolate_apply,
    map_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma powerPoly_degree (x : Vec d) (i : Fin d) : (G.powerPoly x i).natDegree ≤ G.step+1 := by
  rw [natDegree_le_iff_degree_le,powerPoly]
  simpa only [card_range,show G.step+2-1 = G.step+1 by omega] using
    (Lagrange.degree_interpolate_le (s := range (G.step+2)) (fun n => G.pow x n i)
      (Nat.cast_injective (R := ℝ)).injOn)

private lemma powerReal_bool (x : Vec d) (i : Fin d) (n : ℕ) :
    BoolPoly (G.step+1) (fun u : Vertex n => G.powerReal x u.card i) := by
  have h : BoolPoly 1 (fun u : Vertex n => (u.card:ℝ)) := by
    simpa [affine] using Cyclic.Coord.BoolPoly.affine_poly 0 (fun _ : Fin n => (1:ℤ))
  exact (Cyclic.Coord.BoolPoly.grading n).eval h _ (G.powerPoly_degree x i)

theorem powerReal_nat (x : Vec d) (n : ℕ) : G.powerReal x n = G.pow x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < G.step+2
    · exact funext fun i => Lagrange.eval_interpolate_at_node (fun j => G.pow x j i)
        (Nat.cast_injective (R := ℝ)).injOn (mem_range.mpr h)
    have hc : G.Cube (fun u : Vertex n => G.pow x u.card) := by
      simpa only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
        G.cube_power_sum x (fun _ : Fin n => 1) univ
    funext i
    have hw : G.w i ≤ G.step+1 := (G.degree i).trans (Nat.le_succ _)
    have ht := ((G.powerReal_bool x i n).sub ((hc.boolPoly i).weak hw)).alternating (by omega)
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

lemma powerPoly_nat (x : Vec d) (i : Fin d) (n : ℕ) :
    (G.powerPoly x i).eval (n:ℝ) = G.pow x n i := congrFun (G.powerReal_nat x n) i

lemma powerPoly_mul (x : Vec d) (n : ℕ) (i : Fin d) :
    G.powerPoly (G.pow x n) i = (G.powerPoly x i).comp (C (n:ℝ) * X) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨m,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,powerPoly_nat,
    G.pow_mul]

theorem log_pow (x : Vec d) (n : ℕ) : G.log (G.pow x n) = (n:ℝ) • G.log x := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,log_eval,powerPoly_mul,derivative_comp,derivative_C_mul,
    derivative_X,eval_mul,eval_C,eval_comp,eval_X,mul_one]
  simp

#print axioms logWeight_sum
#print axioms powerReal_nat
#print axioms log_pow
end Cyclic.Orders.Nil.Model
