import GowersCorrelation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
Diagonal rescaling. The power of an autocorrelation has a nonnegative
convolution spectrum. Keeping the constant tuples controls the change
of scale in one direction. The estimates use normalized counting measure.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {N l : ℕ} [NeZero N]

theorem weighted_power {α : Type} [Fintype α] (w F : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hm : (∑ a, w a) ≤ 1) (hF : ∀ a, 0 ≤ F a) (hl : 0 < l) :
    (∑ a, w a * F a) ^ l ≤ ∑ a, w a * (F a ^ l) := by
  have h := (convexOn_pow l).map_add_sum_le (t := univ) (w := w) (p := F) (q := (0:ℝ))
    (fun a _ => hw a) (sub_add_cancel 1 _) (fun a _ => hF a)
    (sub_nonneg.mpr hm) (by simp)
  simpa only [smul_eq_mul, mul_zero, zero_add, zero_pow hl.ne'] using h

theorem expect_power {α : Type} [Fintype α] [Nonempty α] (F : α → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hl : 0 < l) : (𝔼 a, F a)^l ≤ 𝔼 a, F a ^ l := by
  let w := fun _ : α => (↑(Fintype.card α) : ℝ)⁻¹
  have h : (∑ a, w a) = 1 := by simp [w, Fintype.card_ne_zero]
  have ht := weighted_power w F (fun _ => by unfold w; positivity) h.le hF hl
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  exact ht

theorem chi_aggregate (b : Fin l → ZMod N) (c t : ZMod N) :
    (∏ j, chi (b j) (c*t)) = chi (c * ∑ j, b j) t := by
  have he (s : Finset (Fin l)) :
      (∏ j ∈ s, chi (b j) (c*t)) = chi (c * ∑ j ∈ s, b j) t := by
    induction s using Finset.induction_on with
    | empty => simp [chi]
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, ih]
      unfold chi
      rw [mul_add, add_mul, AddChar.map_add_eq_mul, mul_comm c (b i), mul_assoc (b i)]
  exact he _

theorem autocorrR_power (g : ZMod N → ℝ) (c t : ZMod N) (l : ℕ) :
    (↑(autocorrR g (c*t)^l) : ℂ) =
      ∑ b : Fin l → ZMod N, chi (c * ∑ j, b j) t * ↑(∏ j, spectrum g (b j)) := by
  rw [Complex.ofReal_pow, autocorrR_cast, autocorr_expansion, Fintype.sum_pow]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib, chi_aggregate, Complex.ofReal_prod, mul_comm]
  rfl

theorem pair_power (f g : ZMod N → ℝ) (c : ZMod N) (l : ℕ) :
    (𝔼 t, autocorrR f t * autocorrR g (c*t)^l) =
    ∑ b : Fin l → ZMod N, spectrum f (c * ∑ j, b j) * ∏ j, spectrum g (b j) := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.ofReal_mul, autocorrR_power,
    mul_sum, ← mul_assoc, expect_sum_comm, ← expect_mul, autocorrR_chi]

theorem pair_rescale [Fact (Nat.Prime N)] {f : ZMod N → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (g : ZMod N → ℝ) {c k : ZMod N} (hc : c ≠ 0) (hl : 0 < l) (hk : k * l = c) :
    (𝔼 t, autocorrR f t * autocorrR g (c*t)) ^ l ≤
      𝔼 t, autocorrR f t * autocorrR g (k*t)^l := by
  have hm : (∑ a, spectrum f (c*a)) ≤ 1 := by
    apply le_trans _ (spectrum_le_one hf)
    exact le_of_eq (Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl))
  rw [autocorrR_pair, pair_power]
  apply le_trans (weighted_power (fun a => spectrum f (c*a)) (spectrum g)
    (fun _ => spectrum_nonneg _ _) hm (spectrum_nonneg _) hl)
  let D := fun a : ZMod N => fun _ : Fin l => a
  have hinj : Function.Injective D := fun _ _ he => congrFun he ⟨0,hl⟩
  let F := fun b : Fin l → ZMod N => spectrum f (k * ∑ j, b j) * ∏ j, spectrum g (b j)
  calc
    _ = ∑ b ∈ univ.image D, F b := by
      rw [sum_image hinj.injOn]
      simp only [F, D, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul,
        ← mul_assoc k, hk]
    _ ≤ ∑ b, F b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (spectrum_nonneg _ _) (prod_nonneg fun _ _ => spectrum_nonneg _ _)

def shifts (f : H → ℝ) (v : Fin l → H) (x : H) := ∏ j, f (x+v j)

omit [Fintype H] in
theorem shifts_bound {f : H → ℝ} (hf : ∀ x, |f x| ≤ 1) (v : Fin l → H) (x : H) :
    |shifts f v x| ≤ 1 := by
  rw [shifts, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _

theorem shifts_autocorr (f : H → ℝ) (l : ℕ) (t : H) :
    (𝔼 v : Fin l → H, autocorrR (shifts f v) t) = autocorrR f t ^ l := by
  have he (x : H) :
      (𝔼 v : Fin l → H, shifts f v x * shifts f v (x+t)) = autocorrR f t ^ l := by
    have h : (𝔼 y, f (x+y) * f (x+y+t)) = autocorrR f t :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    rw [← h, expect_pow, Fintype.piFinset_univ]
    simp only [shifts, prod_mul_distrib, add_right_comm x t]
  unfold autocorrR
  rw [expect_comm]
  exact (expect_congr rfl (fun x _ => he x)).trans (Fintype.expect_const _)

#print axioms pair_rescale
#print axioms shifts_autocorr


omit [Fintype H] in
theorem realFace_shifts (i : Fin d) (f : H → ℝ) (h : Fin d → H) (v : Fin l → H) :
    realFace i (shifts f v) h = shifts (realFace i f h) v := by
  funext x
  unfold realFace shifts
  rw [prod_comm]
  refine prod_congr rfl fun j _ => prod_congr rfl fun w _ => ?_
  rw [vertex, vertex]
  congr 1
  abel

def joint (c : Fin d → ZMod N) (f g : ZMod N → ℝ) : ℝ :=
  𝔼 h, S f h * S g (fun j => c j * h j)

def sectionPair (i : Fin d) (c : Fin d → ZMod N) (f g : ZMod N → ℝ)
    (h : Fin d → ZMod N) : ℝ :=
  𝔼 t, autocorrR (realFace i f h) t *
    autocorrR (realFace i g (fun j => c j * h j)) (c i * t)

theorem joint_sections (i : Fin d) (c : Fin d → ZMod N) (f g : ZMod N → ℝ) :
    joint c f g = 𝔼 h, sectionPair i c f g h := by
  have he (h : Fin d → ZMod N) (t : ZMod N) :
      (fun j => c j * Function.update h i t j) =
        Function.update (fun j => c j * h j) i (c i * t) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  apply Complex.ofReal_inj.mp
  rw [joint, Complex.ofReal_expect, ← expect_update i]
  simp only [he, S_update, sectionPair, Complex.ofReal_expect]

theorem sectionPair_nonneg (i : Fin d) (c : Fin d → ZMod N) (f g : ZMod N → ℝ)
    (h : Fin d → ZMod N) : 0 ≤ sectionPair i c f g h := by
  rw [sectionPair, autocorrR_pair]
  exact sum_nonneg fun _ _ => mul_nonneg (spectrum_nonneg _ _) (spectrum_nonneg _ _)

omit [Fintype H] in
theorem realFace_congr (i : Fin d) (f : H → ℝ) {h h' : Fin d → H}
    (hh : ∀ j, j ≠ i → h j = h' j) : realFace i f h = realFace i f h' := by
  funext x
  refine prod_congr rfl fun w hw => ?_
  have he : (∑ j ∈ w, h j) = ∑ j ∈ w, h' j := sum_congr rfl fun j hj =>
    hh j (by rintro rfl; exact notMem_of_erase_pow hw hj)
  rw [vertex, he, vertex]

theorem sectionPair_rescale [Fact (Nat.Prime N)] (i : Fin d) (c : Fin d → ZMod N)
    {f : ZMod N → ℝ} (hf : ∀ x, |f x| ≤ 1) (g : ZMod N → ℝ)
    (hc : c i ≠ 0) (hl : 0 < l) {k : ZMod N} (hk : k*l = c i) (h : Fin d → ZMod N) :
    sectionPair i c f g h ^ l ≤
      𝔼 v : Fin l → ZMod N, sectionPair i (Function.update c i k) f (shifts g v) h := by
  let F := realFace i f h
  let G := realFace i g (fun j => c j * h j)
  have he : realFace i g (fun j => Function.update c i k j * h j) = G :=
    realFace_congr _ _ fun j hj => by simp [hj]
  apply le_trans (pair_rescale (realFace_bound i hf h) G hc hl hk)
  simp only [sectionPair, Function.update_self, realFace_shifts, he]
  rw [expect_comm (f := fun v : Fin l → ZMod N => fun t => autocorrR F t *
    autocorrR (shifts G v) (k*t))]
  simp only [← mul_expect, shifts_autocorr]
  exact le_rfl

theorem joint_rescale [Fact (Nat.Prime N)] (i : Fin d) (c : Fin d → ZMod N)
    {f : ZMod N → ℝ} (hf : ∀ x, |f x| ≤ 1) (g : ZMod N → ℝ)
    (hc : c i ≠ 0) (hl : 0 < l) {k : ZMod N} (hk : k*l = c i) :
    ∃ v : Fin l → ZMod N, joint c f g ^ l ≤
      joint (Function.update c i k) f (shifts g v) := by
  have he : joint c f g ^ l ≤
      𝔼 v : Fin l → ZMod N, joint (Function.update c i k) f (shifts g v) := by
    simp only [joint_sections i]
    apply le_trans (expect_power _ (sectionPair_nonneg i c f g) hl)
    rw [expect_comm]
    exact expect_le_expect fun h _ => sectionPair_rescale i c hf g hc hl hk h
  obtain ⟨v,_,hv⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨v,hv⟩

#print axioms joint_rescale
end Cyclic.Gowers
