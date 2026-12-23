import OrdersFibreNearFourDefs
import OrdersMomentsNearFourDistance

/-! Discretize only the fractional part of the frequency. For each
fractional bin, the integer translates of its left endpoint are
characters times a fixed one-bounded vector, so Parseval controls
all high scores in that bin simultaneously. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

open Selector

namespace Phase

def center (s : ℝ) (ξ : ZMod p) (y : ZMod p) := phi s y * chi ξ y
def modulate (g : ZMod p → ℝ) (s : ℝ) (y : ZMod p) := ↑(g y) * conj (phi s y)

lemma center_score (g : ZMod p → ℝ) (s : ℝ) (ξ : ZMod p) :
    score g (center s ξ) = (hat (modulate g s) ξ).re := by
  unfold score center hat modulate
  simp only [Complex.re_expect,mul_assoc,← map_mul,Complex.re_ofReal_mul,Complex.conj_re]

lemma center_mass {g : ZMod p → ℝ} (hg : Glue.unit g) (s : ℝ) :
    (∑ ξ, score g (center s ξ)^2) ≤ 1 := by
  have hu (y : ZMod p) : ‖modulate g s y‖ ≤ 1 := by
    rw [modulate,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact mul_le_one₀ (hg _) (norm_nonneg _) (phi_bound _ _)
  apply le_trans _ (spectrum_mass hu)
  refine sum_le_sum fun ξ _ => ?_
  rw [center_score,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

def heavy (g : ZMod p → ℝ) (η s : ℝ) :=
  univ.filter fun ξ => η/10 ≤ score g (center s ξ)

lemma heavy_card {g : ZMod p → ℝ} (hg : Glue.unit g) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ((heavy g η s).card:ℝ) ≤ 100/η^2 := by
  have he : ∑ _ ∈ heavy g η s, (η/10)^2 ≤ 1 := by
    apply le_trans _ (center_mass hg s)
    apply (sum_le_sum (s := heavy g η s) (g := fun i => score g (center s i)^2)
      (fun i hi => pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 2)).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

def bin (R t : ℝ) := ⌊Int.fract t * R⌋₊
def freq (p : ℕ) (t : ℝ) : ZMod p := (⌊t⌋ : ℤ)

lemma bin_lt {R : ℝ} (hR : 0 < R) (t : ℝ) : bin R t < ⌈R⌉₊ :=
  Nat.floor_lt_ceil_of_lt_of_pos (mul_lt_of_lt_one_left hR (Int.fract_lt_one t)) hR

lemma bin_mem {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (bin R t:ℝ) / R ≤ Int.fract t ∧ Int.fract t < (bin R t:ℝ) / R + 1/R := by
  rw [div_le_iff₀ hR,← add_div,lt_div_iff₀ hR]
  exact ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hR.le),Nat.lt_floor_add_one _⟩

lemma decompose (t : ℝ) (y : ZMod p) : phi t y = center (Int.fract t) (freq p t) y := by
  have he := phi_add_int (Int.fract t) ⌊t⌋ y
  rw [Int.fract,sub_add_cancel] at he
  exact he

lemma center_lip (s t : ℝ) (ξ y : ZMod p) :
    ‖center s ξ y - center t ξ y‖ ≤ 8*|s-t| := by
  rw [center,center,← sub_mul,norm_mul,norm_chi,mul_one]
  exact phi_lip _ _ _

def resolution (η B : ℝ) := 8*B+80/η
variable {η B : ℝ}

lemma heavy_of_score {g : ZMod p → ℝ} (hg : Glue.unit g) (hη : 0 < η) (hB : 0 < B)
    {t : ℝ} (ht : η/5 ≤ score g (phi t)) :
    freq p t ∈ heavy g η ((bin (resolution η B) t:ℝ) / resolution η B) := by
  let R := resolution η B
  have hR : 0 < R := by unfold R resolution; positivity
  let u := (bin R t:ℝ)/R
  have he : distance (phi t) (center u (freq p t)) ≤ η/10 := by
    apply distance_le
    intro y
    rw [decompose]
    apply (center_lip _ _ _ _).trans
    obtain ⟨h₁,h₂⟩ := bin_mem hR t
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    have hw : 80 ≤ R * η := by
      unfold R resolution
      rw [add_mul,div_mul_cancel₀ _ hη.ne']
      nlinarith
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₂.le)
      (by norm_num : (0:ℝ) ≤ 8))
    rw [← mul_div_assoc,div_le_iff₀ hR]
    linarith
  exact mem_filter.mpr ⟨mem_univ _,by
    have h := (abs_le.mp ((score_lip hg _ _).trans he)).2
    change η/10 ≤ score g (center u (freq p t))
    linarith only [ht,h]⟩

lemma diameter (hη : 0 < η) (hB : 0 < B) {t u : ℝ}
    (hb : bin (resolution η B) t = bin (resolution η B) u)
    (hf : freq p t = freq p u) (y : ZMod p) :
    ‖phi t y - phi u y‖ ≤ 1/B := by
  have hR : 0 < resolution η B := by unfold resolution; positivity
  rw [decompose t,decompose u,hf]
  apply (center_lip _ _ _ _).trans
  have h₁ := bin_mem hR t
  have h₂ := bin_mem hR u
  rw [hb] at h₁
  have hd : |Int.fract t - Int.fract u| ≤ 1 / resolution η B := abs_le.mpr
    ⟨by linarith,by linarith⟩
  apply (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ hR hB]
  unfold resolution
  linarith [show 0 < 80/η by positivity]

end Phase
open Phase

theorem phi_packed {I : Type} [Fintype I] {η B : ℝ} (hη : 0 < η) (hB : 0 < B)
    {g : ZMod p → ℝ} (hg : Glue.unit g) (α : I → ℝ) :
    Packed η B (100/η^2*(1+8*B+80/η)) g (fun i => phi (α i)) := by
  let R := resolution η B
  have hR : 0 < R := by unfold R resolution; positivity
  let group := fun (j : ℕ) (ξ : ZMod p) =>
    univ.filter (fun i => bin R (α i) = j ∧ freq p (α i) = ξ)
  let family := fun j : ℕ => (heavy g η (j/R)).image (group j)
  refine ⟨(range ⌈R⌉₊).biUnion family,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_biUnion_le : _ ≤ ∑ j ∈ range ⌈R⌉₊, (family j).card)).trans
    rw [Nat.cast_sum]
    have hcount (j : ℕ) : ((family j).card:ℝ) ≤ 100/η^2 :=
      (Nat.cast_le.mpr (card_image_le (f := group j))).trans (heavy_card hg hη (j/R))
    apply (sum_le_sum (s := range ⌈R⌉₊) (fun j _ => hcount j)).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Nat.ceil_lt_add_one hR.le).le.trans
    unfold R resolution
    exact le_of_eq (by ring)
  · intro i hi
    refine ⟨group (bin R (α i)) (freq p (α i)),mem_biUnion.mpr
      ⟨_,mem_range.mpr (bin_lt hR _),mem_image_of_mem _ (heavy_of_score hg hη hB hi)⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
  · intro u hu i hi j hj y
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
    obtain ⟨ξ,_,rfl⟩ := mem_image.mp hb
    obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
    obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
    exact diameter hη hB (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm) y

#print axioms phi_packed
end Cyclic.Orders.NearFour
end
