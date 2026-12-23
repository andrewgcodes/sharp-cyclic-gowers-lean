import CoordFibreMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform estimates on one frequency fibre, independent of the linear form. -/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution Finset Gowers
set_option autoImplicit false
variable {d p : ℕ}

lemma dot_le {u v : Vec d} {a b : ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |dot u v| ≤ d * (a*b) := by
  rw [← Real.norm_eq_abs]
  apply Control.norm_sum_fin
  intro i
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))

/-- Round the coefficients of pL, without any restriction on their magnitudes. -/
def rounded (p : ℕ) (L : Vec d →ₗ[ℝ] ℝ) : Vec d :=
  fun i => (⌊(p:ℝ)*L (unitVec i)⌋ : ℤ)

lemma rounded_integral (p : ℕ) (L : Vec d →ₗ[ℝ] ℝ) : integral (rounded p L) :=
  fun _ => ⟨_,rfl⟩

lemma round_bound (p : ℕ) (L : Vec d →ₗ[ℝ] ℝ) {g : Vec d} {B : ℝ} (hg : ‖g‖ ≤ B) :
    |(p:ℝ) * L g - dot (rounded p L) g| ≤ d * B := by
  let r := fun i => (p:ℝ)*L (unitVec i)
  have he : dot r g = (p:ℝ) * L g := by
    have h := congrArg L (Control.basis_expansion g)
    rw [map_sum] at h
    rw [← h,mul_sum]
    exact sum_congr rfl (fun i _ => by
      rw [map_smul,smul_eq_mul]
      unfold r unitVec Control.e
      ring)
  rw [← he,← sub_dot]
  have hr (i) : |(r - rounded p L) i| ≤ 1 := by
    change |Int.fract (r i)| ≤ 1
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  simpa using dot_le hr (fun i => (abs_coord_le g i).trans hg)

lemma e_cos (x : ℝ) : (e x).re = Real.cos (2*Real.pi*x) := by
  rw [← Complex.exp_ofReal_mul_I_re,e]
  push_cast
  congr 2
  ring

lemma e_diff {s t b : ℝ} (hz : IsZ (s-t-b)) :
    |(e s).re - (e t).re| ≤ 8 * |b| := by
  obtain ⟨n,hn⟩ := hz
  have he : s = t+b+n := by linarith
  rw [he,e_int,e_cos,e_cos]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show 2*Real.pi*(t+b)-2*Real.pi*t = 2*Real.pi*b by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg b)

namespace Base
variable (Y : Base d) {C B : ℝ} {D g : Vec d} {t s : ℝ}

lemma read_bound (a : Vec (dim d)) (i : Id d) : |(Y.read a).get i| ≤ ‖a‖ :=
  by rw [Y.read_get]; exact abs_coord_le _ _

lemma g_bound (a : Vec (dim d)) : ‖(Y.read a).g‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro i
  exact norm_le_pi_norm a (Y.key (.base i))

lemma x_bound {i : Fin d} (hg : ‖g‖ ≤ B) : |Y.x g i| ≤ B := by
  by_cases h : Y.G.w i = 1
  · simpa [x,hor,h] using (abs_coord_le g i).trans hg
  simpa [x,hor,h] using (norm_nonneg _).trans hg

def value (u : Elt d) (t : ℝ) (g : Vec d) :=
  u.c + u.b*t + dot u.B (Y.x g) + dot u.D g + t * dot u.A (Y.x g)

/-- At fixed g all large coefficients disappear from the motion identity. -/
lemma motion_raw {a l : Elt d} (ha : a.g = 0) (hl : l.g = 0)
    (he : Y.op a (Y.lift D t g) = Y.op (Y.lift D s g) l) :
    Y.value a t g - a.t * dot D g = Y.raw l := by
  have ht : a.t+t = s+l.t := congrArg Elt.t he
  have hu := congrArg Y.raw he
  rw [Y.op_raw,Y.op_raw,Y.lift_raw,Y.lift_raw] at hu
  have hh : Y.raw a = a.c := by simp [raw,ha,Y.z_zero]
  simp only [hh,lift,hl,show Y.x 0 = 0 from hor_zero _,dot_zero,mul_zero] at hu
  unfold value
  linarith only [hu,congrArg (fun z => z * dot D g) ht]

lemma motion_integer (hC : Y.G.Control C) {a : Vec (dim d)}
    (ha : Y.H.EquivMod (Y.H.mul a (Y.point D t g)) (Y.point D s g))
    (hs : C^4 * ‖a‖ < 1) (L : ℝ) (hL : IsZ L) :
    IsZ (s*L - t*L - (Y.value (Y.read a) t g + (Y.read a).t * (L - dot D g))) := by
  obtain ⟨l,hl,he⟩ := Model.equiv_iff.mp ha.symm
  have hu := congrArg Y.read he.symm
  simp only [Y.read_mul,point,Y.read_pack] at hu
  have hg : Y.G.mul (Y.read a).g g = Y.G.mul g (Y.read l).g := congrArg Elt.g hu
  have ht : (Y.read a).t+t = s+(Y.read l).t := congrArg Elt.t hu
  have hil := (Y.int_iff _).mp hl
  have ha0 : (Y.read a).g = 0 := by
    have hg' : Y.G.EquivMod (Y.G.mul (Y.read a).g g) g := by
      rw [hg]
      exact (Y.G.equiv_mul hil.2.1 g).symm
    have ht' : Y.G.EquivMod (Y.G.mul 0 g) g := by rw [Y.G.zero_mul]
    apply hC.unique hg' ht'
    rw [norm_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (Y.g_bound a)
      (by have := hC.pos; positivity)).trans_lt hs
  have hl0 : (Y.read l).g = 0 := by
    have e := congrArg (Y.G.mul (Y.G.inv g)) hg
    simpa only [ha0,Model.zero_mul,Model.inv_mul_cancel,Model.inv_mul] using e.symm
  have hv := Y.motion_raw ha0 hl0 hu
  have hval := ((Y.raw_int _ hil).add (hil.1.mul hL)).neg
  convert hval using 1
  linarith only [hv,congrArg (fun z => z * L) ht]

lemma value_bound (a : Vec (dim d)) (ht : |t| ≤ 1) (hg : ‖g‖ ≤ B) :
    |Y.value (Y.read a) t g| ≤ (2+3*d*B) * ‖a‖ := by
  have hc : |(Y.read a).c| ≤ ‖a‖ := Y.read_bound _ .unit
  have hb : |(Y.read a).b*t| ≤ ‖a‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (Y.read_bound _ .linT)
  have hB := dot_le (u := (Y.read a).B) (v := Y.x g)
    (fun i => Y.read_bound a (.linX i)) (fun _ => Y.x_bound hg)
  have hD := dot_le (u := (Y.read a).D) (v := g)
    (fun i => Y.read_bound a (.linZ i)) (fun i => (abs_coord_le _ i).trans hg)
  have hA : |t * dot (Y.read a).A (Y.x g)| ≤ d * (‖a‖ * B) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans
      (dot_le (fun i => Y.read_bound a (.a i)) (fun _ => Y.x_bound hg))
  unfold value
  have add {x y b c : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ c) :
      |x+y| ≤ b+c := (abs_add_le _ _).trans (add_le_add hx hy)
  exact (add (add (add (add hc hb) hB) hD) hA).trans_eq (by ring)

lemma one_step (hC : Y.G.Control C) (L : Vec d →ₗ[ℝ] ℝ) (p : ℕ)
    (hL : IsZ ((p:ℝ) * L g)) (hg : ‖g‖ ≤ B) (ht : |t| ≤ 1) {a : Vec (dim d)}
    (ha : Y.H.EquivMod (Y.H.mul a (Y.point (rounded p L) t g))
      (Y.point (rounded p L) s g)) (hs : C^4 * ‖a‖ < 1) :
    |(e (s*(p*L g))).re - (e (t*(p*L g))).re| ≤ 8*(2+4*d*B)*‖a‖ := by
  apply (e_diff (Y.motion_integer hC ha hs _ hL)).trans
  rw [mul_assoc 8]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hb : |(Y.read a).t| ≤ ‖a‖ := Y.read_bound a .time
  exact (add_le_add (Y.value_bound a ht hg) (mul_le_mul hb (round_bound p L hg)
    (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

#print axioms motion_integer
#print axioms one_step
end Base
end Cyclic.Coord.Fibre
