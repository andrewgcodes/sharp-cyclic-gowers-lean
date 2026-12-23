import OrdersGowersExactFourBias

/-! Fourier support converts the rounded mean back into measured mass.
The number of passive coordinates enters through the side bound only. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n j L : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {w : ZMod p → ℝ}

omit [NeZero p] in
lemma app_congr {y : ZMod p} {l : Vec m} {v : Vec r} (hl : Congruent γ y l)
    (hv : Congruent χ y v) : Congruent (Fin.append γ χ) y (Fin.append l v) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hl i
  | right i => simpa only [Fin.append_right] using hv i

omit [NeZero p] in
lemma app_norm (l : Vec m) (v : Vec r) : ‖Fin.append l v‖ ≤ max ‖l‖ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg l).trans (le_max_left _ _))).mpr ?_
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (norm_le_pi_norm l _).trans (le_max_left _ _)
  | right i =>
    rw [Fin.append_right]
    exact (norm_le_pi_norm v _).trans (le_max_right _ _)

lemma track_box {V : Vec m → ℝ} {a ξ : ZMod p}
    (ha : Tracks γ χ (2^j) V a) (hd : m+r ≤ 2^j)
    (hs : InBox (Fin.append γ χ) L (ξ-a)) :
    Tracks γ χ (2^(j+L+1)) V ξ := by
  intro y l v hl hv
  obtain ⟨z,hz⟩ := ha y l v hl hv
  obtain ⟨c,hc,he⟩ := hs
  obtain ⟨u,hu⟩ := turn_sum (app_congr hl hv) c
  rw [← he] at hu
  obtain ⟨b,hb⟩ := turn_add a (ξ-a) y
  rw [add_sub_cancel] at hb
  refine ⟨z+u+b,?_⟩
  have hh := dot_bound hc (Fin.append l v)
  let R := max ‖l‖ ‖v‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  have hle : |∑ i, (c i:ℝ)*Fin.append l v i| ≤ 2^(j+L)*R := by
    rw [pow_add,mul_assoc]
    exact hh.trans (mul_le_mul (by exact_mod_cast hd) (mul_le_mul_of_nonneg_left
      (app_norm _ _) (by positivity)) (by positivity) (by positivity))
  have hle' := hz.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right j L)) hR)
  rw [abs_le] at hle hle' ⊢
  rw [Int.cast_add,Int.cast_add,pow_succ]
  unfold R at *
  constructor <;> linarith only [hu,hb,hle,hle']

lemma tone_upper (hw : Kernel (Fin.append γ χ) n L w)
    (hd : m+r ≤ 2^j) (hn : 2*j+6 ≤ n) (V : Form m) (ξ : ZMod p) :
    (tone γ w V ξ).re ≤ (if Tracks γ χ (2^(j+L+1)) V ξ then (1:ℝ) else 0) + eps j := by
  have ha := rounded (γ := γ) (χ := χ) V ((Nat.le_add_right _ _).trans hd)
  have h := tone_error hw ha hn ξ
  have ht := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,abs_le] at ht
  split
  · have hp : (𝔼 y, (w y:ℂ)*chi (ξ-index γ V) y).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ((RCLike.norm_expect_le (K := ℂ)).trans ?_)
      simpa only [norm_mul,norm_chi,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (hw.pos _).le] using hw.mean.le
    linarith
  next hne =>
    have he : (𝔼 y, (w y:ℂ)*chi (ξ-index γ V) y) = 0 := by
      by_contra hx
      exact hne (track_box ha hd (hw.support _ hx))
    rw [he,Complex.zero_re] at ht
    linarith

theorem kernel_upper {f : ZMod p → ℝ}
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hd : m+r ≤ 2^j) (hn : 2*j+6 ≤ n) (h : Index p) (V : Form m) :
    bias γ w f h V ≤ mass f h (Tracks γ χ (2^(j+L+1)) V) + eps j := by
  have he := sum_le_sum (s := univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (tone_upper hw hd hn V ξ) (Glue.mass_nn f ![h.1,h.2] ξ)
  simp only [mul_add,sum_add_distrib,← sum_mul] at he
  rw [bias_eq,mass_eq]
  exact he.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (eps_pos j).le (freqMass_bound hf ![h.1,h.2])))

#print axioms kernel_upper
end Cyclic.Orders.NearFour.Exact.Test
end
