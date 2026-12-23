import SharpPartnersDropDefs

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p : ℕ} [NeZero p] {η : ℝ}

namespace Drop

/-- A fixed menu of phases suffices independently of the period or readout. -/
def phases : Finset ℂ := {1,-1,Complex.I,-Complex.I}

lemma phase (z : ℂ) :
    ∃ a ∈ phases, ‖a‖ = 1 ∧ ‖z‖/2 ≤ (conj a * z).re := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with hr | hi
  · have h' : ‖z‖/2 ≤ |z.re| := by linarith
    rcases le_total 0 z.re with hp | hn
    · refine ⟨1,by simp [phases],norm_one,?_⟩
      simpa only [map_one,one_mul,abs_of_nonneg hp] using h'
    · refine ⟨-1,by simp [phases],by simp,?_⟩
      simpa only [map_neg,map_one,neg_mul,one_mul,Complex.neg_re,abs_of_nonpos hn] using h'
  · have h' : ‖z‖/2 ≤ |z.im| := by linarith
    rcases le_total 0 z.im with hp | hn
    · refine ⟨Complex.I,by simp [phases],Complex.norm_I,?_⟩
      simpa only [Complex.conj_I,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,
        abs_of_nonneg hp] using h'
    · refine ⟨-Complex.I,by simp [phases],by simp,?_⟩
      simpa only [map_neg,Complex.conj_I,neg_neg,Complex.I_mul_re,abs_of_nonpos hn] using h'

lemma square (x a v : ℂ) :
    ‖x-a*v‖^2 = ‖x‖^2 + ‖a*v‖^2 - 2 * (conj a * (x * conj v)).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma point (x y v a : ℂ) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖x - clip (y+a*v)‖^2 ≤
      ‖x-y‖^2 + ‖a‖^2 - 2 * (conj a * ((x-y) * conj v)).re := by
  have ht := clip_contract x (y+a*v)
  rw [clip_eq hx,← sub_sub] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  rw [square,norm_mul]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) hv

lemma estimate {f s v : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (a : ℂ) :
    energy f (fun x => clip (s x + a*v x)) ≤
      energy f s + ‖a‖^2 - 2 * (conj a * Regular.pairing (f-s) v).re := by
  unfold energy
  calc
    _ ≤ 𝔼 x, (‖f x - s x‖^2 + ‖a‖^2 - 2 * (conj a * ((f x-s x) * conj (v x))).re) :=
      expect_le_expect (fun x _ => point _ _ _ _ (hf x) (hv x))
    _ = _ := by
      rw [expect_sub_distrib,expect_add_distrib,Fintype.expect_const,Regular.pairing,
        mul_expect,Complex.re_expect,mul_expect]
      rfl

end Drop

theorem drop (he : 0 < η) :
    ∃ (c : ℝ) (L : Finset ℂ), 0 < c ∧ ∀ (p : ℕ) [NeZero p] (f s v : ZMod p → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) → η ≤ ‖Regular.pairing (f-s) v‖ →
      ∃ a ∈ L, energy f (fun x => clip (s x+a*v x)) + c ≤ energy f s := by
  let r := η/2
  have hr : 0 < r := half_pos he
  refine ⟨η^2/4,Drop.phases.image (fun u => (r:ℂ)*u),by positivity,?_⟩
  intro p _ f s v hf hv hp
  obtain ⟨u,hu,hunit,hre⟩ := Drop.phase (Regular.pairing (f-s) v)
  refine ⟨(r:ℂ)*u,mem_image_of_mem _ hu,?_⟩
  apply (add_le_add_left (Drop.estimate (s := s) hf hv ((r:ℂ)*u)) _).trans
  rw [norm_mul,hunit,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le,map_mul,
    Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul]
  have hlow : r ≤ (conj u * Regular.pairing (f-s) v).re := (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2)).trans hre
  have hm := mul_le_mul_of_nonneg_left hlow hr.le
  unfold r at *
  linarith

#print axioms Drop.estimate
#print axioms drop

end Cyclic.Sharp.Balance
end
