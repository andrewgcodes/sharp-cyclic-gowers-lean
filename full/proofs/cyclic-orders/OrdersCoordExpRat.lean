import OrdersCoordLinear
import OrdersCoordRealize

/-! Rational coordinates are preserved in both directions. In particular
the real derivative at the identity of a continuous lattice-preserving
homomorphism has rational entries in the ordered bases. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
set_option autoImplicit false
variable {d e : ℕ}

def rationalPoint (x : Vec d) : Prop := ∀ i, ∃ q : ℚ, x i = q

lemma rationalPoint_of_integral {x : Vec d} (hx : integral x) : rationalPoint x := by
  intro i
  obtain ⟨n,hn⟩ := hx i
  exact ⟨n,by simpa using hn⟩

lemma rationalPoint.add {x y : Vec d} (hx : rationalPoint x) (hy : rationalPoint y) :
    rationalPoint (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by simp only [Pi.add_apply,ha,hb,Rat.cast_add]⟩

lemma rationalPoint.sub {x y : Vec d} (hx : rationalPoint x) (hy : rationalPoint y) :
    rationalPoint (x-y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a-b,by simp only [Pi.sub_apply,ha,hb,Rat.cast_sub]⟩

namespace Model
variable (G : Model d)

lemma logWeight_rat (n : ℕ) : ∃ q : ℚ, G.logWeight n = q := by
  let f := Rat.castHom ℝ
  let p := Lagrange.basis (range (G.step+2)) (Nat.cast : ℕ → ℚ) n
  have h : p.map f = Lagrange.basis (range (G.step+2)) (Nat.cast : ℕ → ℝ) n := by
    simp [p,f,Lagrange.basis,Lagrange.basisDivisor,Polynomial.map_prod,
      Polynomial.map_mul,Polynomial.map_sub]
  refine ⟨(Polynomial.derivative p).eval 0,?_⟩
  rw [logWeight,← h,Polynomial.derivative_map,Polynomial.eval_map]
  simpa only [map_zero] using! Polynomial.eval₂_at_apply (p := Polynomial.derivative p) f 0

lemma mul_rat {x y : Vec d} (hx : rationalPoint x) (hy : rationalPoint y) :
    rationalPoint (G.mul x y) := by
  have h {k : ℕ} {f} (hf : Cross G.w k f) : ∃ q : ℚ, f x y = q := by
    induction hf with
    | zero => exact ⟨0,by simp⟩
    | pair i j =>
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := hy j
      exact ⟨a*b,by simp only [ha,hb,Rat.cast_mul]⟩
    | left i _ ih =>
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a*b,by simp only [ha,hb,Rat.cast_mul]⟩
    | right i _ ih =>
      obtain ⟨a,ha⟩ := hy i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a*b,by simp only [ha,hb,Rat.cast_mul]⟩
    | scale q _ ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨q*a,by simp only [ha,Rat.cast_mul]⟩
    | add _ _ ih ig =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ig
      exact ⟨a+b,by simp only [ha,hb,Rat.cast_add]⟩
    | mono _ _ ih => exact ih
  intro i
  obtain ⟨a,ha⟩ := h (G.law i)
  obtain ⟨b,hb⟩ := hx.add hy i
  exact ⟨a+b,by rw [Rat.cast_add,← hb]; exact sub_eq_iff_eq_add.mp ha⟩

lemma pow_rat {x : Vec d} (hx : rationalPoint x) (n : ℕ) : rationalPoint (G.pow x n) := by
  induction n with
  | zero => exact rationalPoint_of_integral integral_zero
  | succ n ih => exact G.mul_rat ih hx

theorem log_rat {x : Vec d} (hx : rationalPoint x) : rationalPoint (G.log x) := by
  intro i
  choose q hq using G.logWeight_rat
  choose u hu using fun n => G.pow_rat hx n i
  exact ⟨∑ n ∈ range (G.step+2), q n * u n,by
    simp only [log,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hq,hu,Rat.cast_sum,Rat.cast_mul]⟩

theorem exp_rat {x : Vec d} (hx : rationalPoint x) : rationalPoint (G.exp x) := by
  have h (n : ℕ) : rationalPoint (G.liftLog x n) := by
    induction n with
    | zero => exact rationalPoint_of_integral integral_zero
    | succ n ih => exact ih.add (hx.sub (G.log_rat ih))
  exact h (G.step+1)

lemma pow_axis (i : Fin d) (t : ℝ) (n : ℕ) :
    G.pow (axis i t) n = (n:ℝ) • axis i t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [G.pow_succ,ih,G.ordered]
    · rw [Nat.cast_succ,add_smul,one_smul]
    intro j k hj hk
    have hj' : axis i t j ≠ 0 := fun he => hj (by rw [Pi.smul_apply,he,smul_zero])
    exact le_of_eq ((axis_support hj').trans (axis_support hk).symm)

@[simp] lemma log_axis (i : Fin d) (t : ℝ) : G.log (axis i t) = axis i t := by
  simp only [log,pow_axis,smul_smul,← Finset.sum_smul,logWeight_sum,one_smul]

@[simp] lemma exp_axis (i : Fin d) (t : ℝ) : G.exp (axis i t) = axis i t :=
  G.log_injective (by rw [log_exp,log_axis])

variable {G} {J : Model e}

theorem Hom.deriv_rational (h : G.Hom J) (hc : Continuous h.toFun) (i : Fin d) :
    rationalPoint (fderiv ℝ h.toFun 0 (axis i 1)) := by
  have hx : integral (axis i 1) := by simpa using axis_int i 1
  have he := h.log_map hc (axis i 1)
  rw [log_axis] at he
  rw [← he]
  exact J.log_rat (rationalPoint_of_integral (h.lattice _ hx))

#print axioms log_rat
#print axioms exp_rat
#print axioms log_axis
#print axioms Hom.deriv_rational
end Model
end Cyclic.Orders.Nil
