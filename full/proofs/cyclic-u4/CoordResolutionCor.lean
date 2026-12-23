import CoordResolution
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Real-parameter and correlation forms of the resolution estimate. -/
noncomputable section
namespace Cyclic.Coord.Resolution
set_option autoImplicit false
open scoped BigOperators
variable {d M N : ℕ}

lemma log_budget (d : ℕ) (hM : 1 ≤ M) {R : ℝ} (hR : 2 ≤ R) :
    ∃ L : ℕ, (M : ℝ) ≤ 2^L ∧ R ≤ 2^L ∧
      (copies d L : ℝ) ≤ 8001 * Real.logb 2 (2*(1+(d:ℝ))*M*R) := by
  let a := 2*(1+(d:ℝ))*M*R
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 1 ≤ R := by linarith
  have h1 : 1 ≤ 2*(1+(d:ℝ)) := by linarith
  have ha : 2 + (d:ℝ) ≤ a := by
    exact (show 2 + (d:ℝ) ≤ 2*(1+(d:ℝ)) by linarith).trans
      ((le_mul_of_one_le_right (by positivity) hm).trans
        (le_mul_of_one_le_right (by positivity) hr))
  have ha' : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let t := Real.logb 2 a
  have ht : 1 ≤ t := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) ha0).mpr
    (by simpa using ha')
  have hL : a ≤ (2:ℝ)^⌈t⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) ha0).mp (Nat.le_ceil t)
  have hn : (Nat.log 2 (2+d) : ℝ) ≤ t := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) ha0).mpr
    rw [Real.rpow_natCast]
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (x := 2+d) (by omega) :
      (2:ℝ)^Nat.log 2 (2+d) ≤ 2+(d:ℝ)) ha
  refine ⟨⌈t⌉₊,?_,?_,?_⟩
  · exact ((le_mul_of_one_le_left (Nat.cast_nonneg _) h1).trans
      (le_mul_of_one_le_right (by positivity) hr)).trans hL
  · exact (le_mul_of_one_le_left (by linarith : 0 ≤ R)
      (one_le_mul_of_one_le_of_one_le h1 hm)).trans hL
  · change (copies d ⌈t⌉₊ : ℝ) ≤ 8001*t
    unfold copies bits
    push_cast
    linarith only [hn,ht,Nat.ceil_lt_add_one (zero_le_one.trans ht)]

/-- The dimension and metric assertions with a real resolution parameter. -/
theorem manuscript (G : Model d) (hM : 1 ≤ M) (hG : G.PresentationHeight M)
    {R : ℝ} (hR : 2 ≤ R) :
    ∃ e : ℕ, (e : ℝ) ≤ 8001 * (1+(d:ℝ))^3 * Real.logb 2 (2*(1+(d:ℝ))*M*R) ∧
      ∃ H : Model e, H.Rationality 2 ∧ H.PresentationHeight 2 ∧
      ∃ φ : Model.Hom G H,
        (∀ x y, H.EquivMod (φ.toFun x) (φ.toFun y) ↔ G.EquivMod x y) ∧
        (∀ x y, (lip d)⁻¹ ≤ H.dist (φ.toFun x) (φ.toFun y) ∨
          max (G.dist x y) (G.wordDist x y) ≤ R⁻¹ * H.dist (φ.toFun x) (φ.toFun y)) ∧
        ∀ F, G.Decoder 1 R F → ∃ F', H.Decoder 1 (4 * lip d) F' ∧
          ∀ x, F' (φ.toFun x) = F x := by
  obtain ⟨L,hL,hr,hb⟩ := log_budget d hM hR
  obtain ⟨e,he,H,h1,h2,φ,hi,hs⟩ := geometric G M L hM hG hL
  have hp : 1 ≤ lip d := by unfold lip; exact one_le_pow₀ (by linarith)
  have hpos := zero_lt_one.trans_le hp
  have hR' : 0 < R := by linarith
  refine ⟨e,?_,H,h1,h2,φ,hi,?_,?_⟩
  · have he' : (e:ℝ) ≤ (copies d L : ℝ) * (1+(d:ℝ))^3 := by exact_mod_cast he
    exact he'.trans ((mul_le_mul_of_nonneg_right hb (by positivity :
      0 ≤ (1+(d:ℝ))^3)).trans_eq (by ring))
  · intro x y
    rcases hs x y with h|h
    · left
      simpa using (inv_mul_le_iff₀ hpos).mpr h
    right
    exact (le_inv_mul_iff₀ hR').mpr ((mul_le_mul_of_nonneg_right hr
      (le_max_of_le_left (G.dist_nonneg x y))).trans h)
  · intro F hf
    have h : ∀ x y, ‖F x - F y‖ ≤ (2 * lip d) * H.dist (φ.toFun x) (φ.toFun y) := by
      intro x y
      rcases hs x y with hd|hd
      · apply (norm_sub_le _ _).trans
        linarith [hf.1 x,hf.1 y]
      exact (hf.2 _ _).trans ((mul_le_mul hr (le_max_left _ _) (G.dist_nonneg x y)
        (by positivity)).trans (hd.trans (le_mul_of_one_le_left (H.dist_nonneg _ _)
          (by linarith))))
    obtain ⟨u,hu,heq⟩ := H.extend_decoder _ F (by positivity) hf.1 h
    refine ⟨u,hu.mono le_rfl ?_,heq⟩
    rw [← mul_assoc]
    have h' : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

/-- Correlation loss after normalization is the full Lipschitz norm bound. -/
theorem target [NeZero N] (G : Model d) (L : ℕ) (hM : 1 ≤ M)
    (hG : G.PresentationHeight M) (hbits : (M:ℝ) ≤ 2^L)
    {g : Vec d} (hg : G.Linear N g) {F : Vec d → ℂ} (hF : G.Decoder 1 ((2:ℝ)^L) F)
    (f : ZMod N → ℂ) {η : ℝ} (hη : η ≤ ‖𝔼 n, f n * F (G.orbit g n)‖) :
    Target (copies d L * (1+d)^3) (η/(1+lip d)) f := by
  obtain ⟨e,he,H,ha,hb,φ,u,hu,hue⟩ := resolve G M L hM hG hbits F hF
  have hl : 0 ≤ lip d := by unfold lip; positivity
  obtain ⟨A,B,hA,hB,hAB,hdec⟩ := hu.normalize hl
  refine ⟨e,he,H,ha,hb,φ.toFun g,φ.linear hg,_,A,B,hA,hB,hAB.le,hdec,?_⟩
  let z : ℂ := ((1+lip d)⁻¹ : ℝ)
  have heq : (𝔼 n, f n * (z * u (H.orbit (φ.toFun g) n))) =
      z * (𝔼 n, f n * F (G.orbit g n)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    rw [Model.orbit,← φ.pow,hue,mul_left_comm]
    rfl
  change η/(1+lip d) ≤ ‖𝔼 n, f n * (z * u (H.orbit (φ.toFun g) n))‖
  rw [heq,norm_mul,div_eq_inv_mul]
  have hz : ‖z‖ = (1+lip d)⁻¹ := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hz]
  exact mul_le_mul_of_nonneg_left hη (by positivity)

#print axioms manuscript
#print axioms target
end Cyclic.Coord.Resolution
