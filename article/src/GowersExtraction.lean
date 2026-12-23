import GowersLift

/-!
Section 13.1, quantitative form. The hypotheses use prescribed frequencies on
any set of density at least η. The real lift meets exactly the input to the
quadratic agreement theorem, with K = (2/η)^256. Primality is not needed here.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open Counting
variable {p : ℕ} [NeZero p]

def graphK (η : ℝ) : ℝ := (2/η)^256

theorem graphK_ge {η : ℝ} (hη : 0 < η) (he : η ≤ 1) : 2 ≤ graphK η := by
  have h : 2 ≤ 2 / η := (le_div_iff₀ hη).mpr (by linarith)
  exact h.trans (le_self_pow₀ (le_trans (by norm_num) h) (by decide))

theorem graphK_bound {η : ℝ} (hη : 0 < η) :
    1 / graphK η ≤ η^256 / 2 / 3^8 := by
  rw [graphK, div_pow, div_div_eq_mul_div, one_mul, ← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

theorem power_floor {η : ℝ} (hη : 0 ≤ η) (he : η ≤ 1) (hd : d ≤ 2) :
    η^256 ≤ (η^2)^(2^(2^d)*8) := by
  rw [← pow_mul]
  apply pow_le_pow_of_le_one hη he
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  have h' := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  omega

theorem args_size (d : ℕ) (p : ℕ) [NeZero p] :
    size (Args d (ZMod p)) = (p:ℝ)^d := by
  simp [Args, size, ZMod.card]

theorem graph_density {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (hd : d ≤ 2)
    {A : Args d (ZMod p) → Prop} {ξ : Args d (ZMod p) → ZMod p}
    {η : ℝ} (hη : 0 < η) (ha : η ≤ Cube.pr A)
    (hm : ∀ a, A a → η ≤ freqMass f a (ξ a))
    (hp : 56 / η^256 ≤ size (Args d (ZMod p))) :
    ∃ r : Args d (ZMod p) → ZMod 3,
      1 / graphK η ≤ Cube.pr (Cube.valid A (liftFreq ξ r)) := by
  have hc := (power_floor hη.le (ha.trans (Cube.pr_range A).2) hd).trans
    (graph_cubes hf hd hη.le ha hm)
  have he : 28 / size (Args d (ZMod p)) ≤ η^256 / 2 := by
    rw [div_le_iff₀ (size_pos _)]
    rw [div_le_iff₀ (by positivity)] at hp
    linarith
  obtain ⟨r,hr⟩ := exists_lift A ξ
  refine ⟨r,(graphK_bound hη).trans (le_trans ?_ hr)⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hc,he]

theorem e_int (t : ℝ) (n : ℤ) : e (t+n) = e t := by
  unfold e
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add, mul_comm _ (n:ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [Fintype H] [AddCommGroup H] in
theorem liftFreq_int (ξ : H → ZMod p) (r : H → ZMod 3) (a : H) :
    ∃ n : ℤ, (p:ℝ) * liftFreq ξ r a = (n:ℝ) := by
  refine ⟨↑(ξ a).val + (p:ℤ)*offset (r a),?_⟩
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [liftFreq, mul_add, mul_div_cancel₀ _ hp]
  push_cast
  rfl

omit [Fintype H] [AddCommGroup H] in
theorem liftFreq_e (ξ : H → ZMod p) (r : H → ZMod 3) (a : H) (y : ZMod p) :
    e (liftFreq ξ r a * y.val) = chi (ξ a) y := by
  rw [chi_val, liftFreq, add_mul, div_mul_eq_mul_div]
  have h : (↑(offset (r a)) : ℝ) * y.val = ↑(offset (r a) * (y.val:ℤ)) := by push_cast; rfl
  rw [h,e_int]

theorem frequency_lift {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hd : 1 ≤ d) (hd' : d ≤ 2) {A : Args d (ZMod p) → Prop}
    {ξ : Args d (ZMod p) → ZMod p} {η : ℝ} (hη : 0 < η)
    (ha : η * size (Args d (ZMod p)) ≤ num A)
    (hm : ∀ a, A a → η ≤ freqMass f a (ξ a)) (hp : 56 / η^256 ≤ p) :
    2 ≤ graphK η ∧ ∃ g₀ : Args d (ZMod p) → ℝ,
      (∀ a, ∃ n : ℤ, -1 ≤ n ∧ n ≤ 1 ∧ g₀ a = (↑(ξ a).val : ℝ)/p + (n:ℝ)) ∧
      (∀ a, ∃ n : ℤ, (p:ℝ) * g₀ a = (n:ℝ)) ∧
      (∀ a y, e (g₀ a * (y : ZMod p).val) = chi (ξ a) y) ∧
      size (Args d (ZMod p))^4 / graphK η ≤ Cube.cubeCount A g₀ := by
  have hA := (Cube.le_pr A η).mpr ha
  have hs : (p:ℝ) ≤ size (Args d (ZMod p)) := by
    rw [args_size]
    exact le_self_pow₀ (by exact_mod_cast (NeZero.pos p : 0 < p)) (by omega)
  obtain ⟨r,hr⟩ := graph_density hf hd' hη hA hm (hp.trans hs)
  refine ⟨graphK_ge hη (hA.trans (Cube.pr_range _).2),liftFreq ξ r,fun a => ?_,
    liftFreq_int ξ r,liftFreq_e ξ r,?_⟩
  · exact ⟨_,(offset_bounds (r a)).1,(offset_bounds (r a)).2,rfl⟩
  · rw [Cube.le_pr, Cube.valid_count, Cube.box_size, one_div, inv_mul_eq_div] at hr
    exact hr

#print axioms graph_density
#print axioms frequency_lift
end Cyclic.Gowers
