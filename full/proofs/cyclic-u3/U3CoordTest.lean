import U3CoordShift
import GowersTransfer
import GowersExtraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Operations on linear periodic tests and normalization of correlation. -/
noncomputable section
namespace Cyclic.U3
open Coord
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {N d e D D' : ℕ} {A L L' η : ℝ}

lemma phase_add (x y : ℝ) : Gowers.e (x+y) = Gowers.e x * Gowers.e y := by
  simp only [Gowers.e,Complex.ofReal_add,mul_add,Complex.exp_add]
lemma phase_norm (x : ℝ) : ‖Gowers.e x‖ = 1 := by
  have h : Gowers.e x = Complex.exp (((2*Real.pi*x : ℝ) : ℂ) * Complex.I) := by
    unfold Gowers.e
    push_cast
    congr 1
    ring
  rw [h,Complex.norm_exp_ofReal_mul_I]
lemma phase_lip (x y : ℝ) : ‖Gowers.e x - Gowers.e y‖ ≤ 8 * |x-y| := by
  have h : Gowers.e x - Gowers.e y = (Gowers.e (x-y) - 1) * Gowers.e y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  have e : Gowers.e (x-y) =
      Complex.exp (Complex.I * ((2*Real.pi*(x-y) : ℝ) : ℂ)) := by
    unfold Gowers.e
    push_cast
    congr 1
    ring
  rw [h,norm_mul,phase_norm,mul_one,e]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

namespace H
variable {F : H d → ℂ} {G : H e → ℂ}

lemma Decoder.conj (hf : Decoder A L F) : Decoder A L (fun x => conj (F x)) := by
  refine ⟨fun x => by simpa using hf.1 x,fun x y => ?_⟩
  simpa only [← map_sub,Complex.norm_conj] using hf.2 x y

lemma Decoder.prod (hf : Decoder 1 L F) (hg : Decoder 1 L' G) (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    Decoder 1 (L+L') (fun x : H (d+e) => F (H.left x) * G (right x)) := by
  constructor
  · intro x
    rw [norm_mul]
    exact mul_le_one₀ (hf.1 _) (norm_nonneg _) (hg.1 _)
  intro x y
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F (H.left y)*G (right x)) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,add_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (norm_nonneg _) (hg.1 _)).trans
      ((hf.2 _ _).trans (mul_le_mul_of_nonneg_left (dist_left x y) hL)))
    ((mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)).trans
      ((hg.2 _ _).trans (mul_le_mul_of_nonneg_left (dist_right x y) hL')))

lemma Decoder.scale (hf : Decoder A L F) (z : ℂ) :
    Decoder (‖z‖*A) (‖z‖*L) (fun x => z * F x) := by
  refine ⟨fun x => ?_,fun x y => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.1 _) (norm_nonneg _)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 _ _) (norm_nonneg _)

lemma circle (i : Fin d) : Decoder 1 8 (fun x : H d => Gowers.e (x.s i)) := by
  apply decoder_of_steps (by norm_num) (fun x => (phase_norm _).le)
  · intro x b hb
    obtain ⟨z,hz⟩ := hb.1 i
    simp only [mul_s,Pi.add_apply,hz,Gowers.e_int]
  · intro b x
    apply (phase_lip _ _).trans
    simp only [mul_s,Pi.add_apply,add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (b.abs_s _) (by norm_num)

end H

variable [NeZero N] {f g : ZMod N → ℂ}

namespace Test
lemma mono (h : Test D L f) (hd : D ≤ D') (hl : L ≤ L') : Test D' L' f := by
  obtain ⟨d,h₁,g,hg,F,hF,e⟩ := h
  exact ⟨_,h₁.trans hd,g,hg,F,hF.mono le_rfl hl,e⟩

lemma «conj» (h : Test D L f) : Test D L (fun x => conj (f x)) := by
  obtain ⟨d,hd,g,hg,F,hF,e⟩ := h
  exact ⟨_,hd,g,hg,_,hF.conj,fun n => congrArg _ (e n)⟩

lemma mul (hf : Test D L f) (hg : Test D' L' g) (hl : 0 ≤ L) (hl' : 0 ≤ L') :
    Test (D+D') (L+L') (fun x => f x * g x) := by
  obtain ⟨d,hd,u,hu,F,hF,he⟩ := hf
  obtain ⟨e,he',v,hv,G,hG,heG⟩ := hg
  refine ⟨_,Nat.add_le_add hd he',_,hu.append hv,_,hF.prod hG hl hl',fun n => ?_⟩
  simpa only [H.orbit,H.left_pow,H.right_pow,H.left_append,H.right_append] using
    congrArg₂ (· * ·) (he n) (heG n)

lemma affine (h : Test D L f) (hl : 0 ≤ L) (a b : ZMod N) :
    Test D (L*3) (fun n => f (a+b*n)) := by
  obtain ⟨d,hd,g,hg,F,hF,e⟩ := h
  obtain ⟨u,hu,h⟩ := H.restrict hg a b
  obtain ⟨G,hG,he⟩ := h hF hl
  exact ⟨_,hd,u,hu,G,hG,fun n => (he n).trans (e _)⟩

theorem chi (ξ : ZMod N) : Test 1 8 (Gowers.chi ξ) := by
  let h : H 1 := ⟨fun _ => (ξ.val : ℝ)/N,0,0⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hh : H.Linear N h := by
    refine ⟨fun i => ⟨ξ.val,?_⟩,fun i => ⟨0,?_⟩,fun i => ⟨0,?_⟩⟩
    · rw [H.pow_s]
      change (N:ℝ)*((ξ.val:ℝ)/N) = _
      rw [mul_comm,div_mul_cancel₀ _ hn]; simp
    · rw [H.pow_t]; simp [h]
    · rw [H.pow_z]; simp [h]
  refine ⟨1,le_rfl,h,hh,_,H.circle 0,fun n => ?_⟩
  simp only [H.orbit,H.pow_s,h,Gowers.chi_val]
  congr 1
  ring

lemma bound (h : Test D L f) (n : ZMod N) : ‖f n‖ ≤ 1 := by
  obtain ⟨_,_,_,_,_,hf,e⟩ := h
  rw [← e]; exact hf.1 _

theorem target (h : Test D L g) (hl : 0 ≤ L) (hc : η ≤ Gowers.corr f g) :
    Target D (η/(1+L)) f := by
  obtain ⟨d,hd,u,hu,F,hF,he⟩ := h
  let z : ℂ := ((1+L)⁻¹ : ℝ)
  have hz : ‖z‖ = (1+L)⁻¹ := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine ⟨d,hd,u,hu,_,_,_,by positivity,by positivity,?_,hF.scale z,?_⟩
  · rw [← mul_add,hz,inv_mul_cancel₀ (by positivity)]
  · have eq : (𝔼 n, f n * (z * F (u.orbit n))) = z * (𝔼 n, f n * g n) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro n _
      rw [he,mul_left_comm]
    rw [div_eq_inv_mul]
    change _ ≤ ‖𝔼 n, f n * (z * F (u.orbit n))‖
    rw [eq,norm_mul,hz]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
end Test

lemma Target.mono {η' : ℝ} (h : Target D η f) (hd : D ≤ D') (he : η' ≤ η) : Target D' η' f := by
  obtain ⟨_,h₁,g,hg,F,A,L,ha,hl,hs,hF,hc⟩ := h
  exact ⟨_,h₁.trans hd,g,hg,F,A,L,ha,hl,hs,hF,he.trans hc⟩

#print axioms Test.mul
#print axioms Test.chi
#print axioms Test.affine
#print axioms Test.target
end Cyclic.U3
