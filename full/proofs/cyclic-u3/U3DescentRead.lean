import U3DescentNear
import GowersCutoff

/-! At a correctly guessed integer vector, polarization recovers the
specified character exactly. Integer coefficients may be arbitrarily
large. Only their fractional remainders enter the smooth correction. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord Finset
set_option autoImplicit false

variable {d p : ℕ} [NeZero p]

def part (α : Vec d) (v : Fin d → ℤ) (x : H (dim d)) (i : Fin d) : ℝ :=
  (x.z (pos 0 i) - x.z (pos 1 i) - x.z (pos 2 i)) + (v i:ℝ)*x.t (pos 2 i) +
    Int.fract (α i) * (x.s (clk d) * (x.s (pos 1 i) + (v i:ℝ)))

def angle (C : ℝ) (α : Vec d) (v : Fin d → ℤ) (x : H (dim d)) : ℝ :=
  (x.t (clk d) + Int.fract C * x.s (clk d)) + ∑ i, part α v x i

lemma part_point (C : ℝ) (α r : Vec d) (τ : ℝ) (v : Fin d → ℤ) (i : Fin d) :
    part α v (point C α r τ) i = α i * (r i + (v i:ℝ)) * τ := by
  simp only [part,point_z,point_t,point_s,weights_pos,mix_zero,mix_one,mix_two,
    mix_clk,quad_mix,Int.fract]
  ring

lemma angle_point (C : ℝ) (α r : Vec d) (τ : ℝ) (v : Fin d → ℤ) :
    angle C α v (point C α r τ) = (C + ∑ i, α i * (r i + (v i:ℝ))) * τ := by
  rw [angle,add_mul C,sum_mul]
  simp only [part_point,point_t,point_s,weights_clk,mix_clk,← add_mul,Int.floor_add_fract]

lemma character {C : ℝ} {α β : Vec d} {s v : Fin d → ℤ} {a ξ : ZMod p}
    (h : (ξ.val:ℝ)/p = C + ∑ i, α i * (Int.fract (Denom.affine β s a i) + (v i:ℝ)))
    (y : ZMod p) :
    Gowers.e (angle ((p:ℝ)*C) (fun i => (p:ℝ)*α i) v
      (site ((p:ℝ)*C) (fun i => (p:ℝ)*α i) β s a y)) = Gowers.chi ξ y := by
  rw [Gowers.chi_val,site,angle_point]
  congr 1
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [reduced,mul_assoc,← mul_sum,← mul_add,← h,clock]
  field_simp

def sample (C : ℝ) (α β : Vec d) (s v : Fin d → ℤ) (a y : ZMod p) : ℂ :=
  (Gowers.cutoff y : ℂ) * Gowers.e (angle C α v (site C α β s a y))

omit [NeZero p] in
lemma sample_norm (C : ℝ) (α β : Vec d) (s v : Fin d → ℤ) (a y : ZMod p) :
    ‖sample C α β s v a y‖ ≤ 1 := by
  rw [sample,norm_mul,phase_norm,mul_one,Complex.norm_real,Gowers.cutoff,
    Real.norm_of_nonneg (Gowers.circleCut_nonneg _)]
  exact Gowers.circleCut_le _

/-- The inherited tent lives in [1/8,3/8], away from both ends of
the time interval. This lets a nearby quotient point use the same clock. -/
lemma clock_inside (y : ZMod p) (hy : Gowers.cutoff y ≠ 0) :
    1/8 ≤ clock y ∧ clock y ≤ 3/8 := by
  have ht : ((clock y : ℝ) : AddCircle (1:ℝ)) ∈ tsupport Gowers.circleCut :=
    subset_tsupport Gowers.circleCut hy
  have hu := Gowers.circleCut_support (show clock y ∈ Set.Ico (0:ℝ) 1 from clock_range y) ht
  have hv := Gowers.circleCut_near ht
  obtain ⟨h₀,h₁⟩ := hu
  rw [dist_eq_norm,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one,abs_le]; constructor <;> linarith),abs_le] at hv
  constructor <;> linarith

omit [NeZero p] in
lemma cutoff_lip (x y : ZMod p) (h : |clock x-clock y| ≤ 1/2) :
    ‖(Gowers.cutoff x:ℂ) - (Gowers.cutoff y:ℂ)‖ ≤ |clock x-clock y| := by
  have he := Gowers.circleCut_lipschitz.dist_le_mul
    ((clock x : ℝ) : AddCircle (1:ℝ)) ↑(clock y)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rwa [abs_one])] at he
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact he

#print axioms character
#print axioms clock_inside

end Cyclic.U3.Guess
