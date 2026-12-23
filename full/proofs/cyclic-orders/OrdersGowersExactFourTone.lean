import OrdersGowersExactFourRound
import ControlPeriodChar

/-! Compare a linear test with a character on a Bohr neighbourhood.
Leakage costs at most twice its mass. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open Control.Period (phase_step phase_norm)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p m r n j L : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {w : ZMod p → ℝ}

lemma exp_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

omit [NeZero p] in
lemma vec_congr (γ : Fin m → ZMod p) (y : ZMod p) : Congruent γ y (vec γ y) :=
  fun i => center_congruent (γ i*y)

omit [NeZero p] in
lemma vec_le {y : ZMod p} (h : Bohr (Fin.append γ χ) (eps n) y) :
    max ‖vec γ y‖ ‖vec χ y‖ ≤ eps n := by
  apply max_le
  · refine (pi_norm_le_iff_of_nonneg (eps_pos _).le).mpr fun i => ?_
    simpa only [vec,Fin.append_left,Real.norm_eq_abs] using h (i.castAdd r)
  refine (pi_norm_le_iff_of_nonneg (eps_pos _).le).mpr fun i => ?_
  simpa only [vec,Fin.append_right,Real.norm_eq_abs] using h (i.natAdd m)

def tone (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (V : Vec m → ℝ)
    (ξ : ZMod p) : ℂ := 𝔼 y, (w y : ℂ) * (chi ξ y * e (-V (vec γ y)))

lemma tone_error (hw : Kernel (Fin.append γ χ) n L w) {V : Vec m → ℝ}
    {a : ZMod p} (ha : Tracks γ χ (2^j) V a) (hn : 2*j+6 ≤ n) (ξ : ZMod p) :
    ‖tone γ w V ξ - 𝔼 y, (w y:ℂ)*chi (ξ-a) y‖ ≤ eps j := by
  have hy (y : ZMod p) : ‖(w y:ℂ)*(chi ξ y * e (-V (vec γ y))) -
      (w y:ℂ)*chi (ξ-a) y‖ ≤
      w y * (2^3 * ((2:ℝ)^j * eps n)) +
        2 * (if Bohr (Fin.append γ χ) (eps n) y then 0 else w y) := by
    have hw' := (hw.pos y).le
    have h : chi ξ y = chi (ξ-a) y * chi a y := by
      rw [chi,chi,chi,← AddChar.map_add_eq_mul,← add_mul,sub_add_cancel]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw',h,mul_assoc,← mul_sub_one,
      norm_mul,norm_chi,one_mul]
    split
    next h =>
      obtain ⟨z,hz⟩ := ha y _ _ (vec_congr γ y) (vec_congr χ y)
      have he := hz.trans (mul_le_mul_of_nonneg_left (vec_le h) (by positivity))
      rw [chi_val,← exp_add,← sub_eq_add_neg,
        show (a.val:ℝ)*y.val/p - V (vec γ y) = (a.val:ℝ)*y.val/p - V (vec γ y) - (z:ℝ) + z from (sub_add_cancel _ _).symm,
        e_int,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left ((phase_step _).trans
        (mul_le_mul_of_nonneg_left (by rwa [Real.norm_eq_abs]) (by norm_num))) hw'
    have hu : ‖chi a y * e (-V (vec γ y)) - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_chi,phase_norm,norm_one]
      norm_num
    exact (mul_le_mul_of_nonneg_left hu hw').trans
      (by
        rw [mul_comm (w y)]
        exact le_add_of_nonneg_left (by have := eps_pos n; positivity))
  rw [tone,← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ((expect_le_expect (fun y _ => hy y)).trans ?_)
  rw [expect_add_distrib,← expect_mul,← mul_expect,hw.mean,one_mul]
  have hle := hw.leakage.trans (eps_le hn)
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (eps_le hn) (by positivity : 0 ≤ (2:ℝ)^j)) (by norm_num : (0:ℝ) ≤ 2^3))
    (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [eps,eps,show 2*j+6 = j+j+6 by omega,pow_add,pow_add]
  have ht : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  field_simp
  linarith

#print axioms tone_error
end Cyclic.Orders.NearFour.Exact.Test
end
