import U3DescentChart

/-! On a chart, the angular variation modulo integers costs at most
(2 + d(11 + 2·2^n)) times the step size. The unbounded frequency
multipliers are already in the Heisenberg coordinates. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord Finset
set_option autoImplicit false

variable {d n : ℕ} {ρ : ℝ} {x y : H (dim d)} {v : Fin d → ℤ}

def Small (n : ℕ) (v : Fin d → ℤ) := ∀ i, (v i).natAbs ≤ 2^n

lemma Small.abs_le (hv : Small n v) (i : Fin d) : |(v i:ℝ)| ≤ 2^n := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs]
  exact_mod_cast hv i

lemma fract_mul_le (a s t : ℝ) : |Int.fract a * s - Int.fract a * t| ≤ |s-t| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

lemma Chart.mixed (h : Chart ρ x y) (hv : Small n v) (i : Fin d) :
    |y.s (clk d) * (y.s (pos 1 i) + (v i:ℝ)) - x.s (clk d) * (x.s (pos 1 i) + (v i:ℝ))| ≤
      (2 + (2:ℝ)^n)*ρ := by
  have hp := h.nonneg
  have he : |x.s (pos 1 i) + (v i:ℝ)| ≤ 1 + 2^n :=
    (abs_add_le _ _).trans (add_le_add (h.left_bound i) (hv.abs_le i))
  rw [show y.s (clk d) * (y.s (pos 1 i) + (v i:ℝ)) -
       x.s (clk d) * (x.s (pos 1 i) + (v i:ℝ)) =
      y.s (clk d) * (y.s (pos 1 i) - x.s (pos 1 i)) +
       (y.s (clk d)-x.s (clk d)) * (x.s (pos 1 i) + (v i:ℝ)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul h.clock_bound (h.left i) (abs_nonneg _) zero_le_one,
    mul_le_mul h.clock he (abs_nonneg _) hp]

lemma Chart.part_near (h : Chart ρ x y) (α : Vec d) (hv : Small n v) (i : Fin d) :
    Near ((11 + 2*(2:ℝ)^n)*ρ) (part α v x i) (part α v y i) := by
  have hc := ((h.central (pos 0 i)).sub (h.central (pos 1 i))).sub (h.central (pos 2 i))
  have ht := ((h.horizontal (pos 2 i)).times (v i)).mono
    (mul_le_mul_of_nonneg_right (hv.abs_le i) h.nonneg)
  have hm := Near.of_abs ((fract_mul_le (α i) _ _).trans (h.mixed hv i))
  exact ((hc.add ht).add hm).mono (by ring_nf; exact le_rfl)

lemma Chart.angle_near (h : Chart ρ x y) (C : ℝ) (α : Vec d) (hv : Small n v) :
    Near ((2 + (d:ℝ)*(11 + 2*(2:ℝ)^n))*ρ) (angle C α v x) (angle C α v y) := by
  have hc := (h.horizontal (clk d)).add (Near.of_abs ((fract_mul_le C _ _).trans h.clock))
  have hs := Near.sum (f := part α v x) (g := part α v y) (h.part_near α hv)
  exact (hc.add hs).mono (by ring_nf; exact le_rfl)

def lip (n d : ℕ) : ℝ := 1024 * ((d:ℝ)+1) * 2^n

lemma lip_large (n d : ℕ) : 96 ≤ lip n d := by
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  unfold lip
  linarith only [hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (by positivity : 0 ≤ (2:ℝ)^n)]

lemma total_le (n d : ℕ) : 3*(1 + 8*(2 + (d:ℝ)*(11 + 2*(2:ℝ)^n))) ≤ lip n d := by
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  unfold lip
  linarith only [hp,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg d),
    Nat.cast_nonneg (α := ℝ) d]

#print axioms Chart.angle_near
#print axioms total_le

end Cyclic.U3.Guess
