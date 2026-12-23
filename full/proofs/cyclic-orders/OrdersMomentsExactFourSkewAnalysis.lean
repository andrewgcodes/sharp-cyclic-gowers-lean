import OrdersMomentsExactFourPeak

/-! On a narrower Bohr set the image of the skew map is a fixed
finite alphabet. No radius in this step depends on the prime. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open ProductKernel (eps_antitone shift_bits)
open scoped ComplexConjugate
namespace Skew
variable {p d e r L q : ℕ} [NeZero p] {U : Fin d → ZMod p} {V : Fin e → ZMod p}
  {A : Fin r → ZMod p} {b : Fin r → ℤ} {f : ZMod p → ℂ} {l : ZMod p → ZMod p}

lemma Test.mono (h : Test L f U l) (hUV : Set.range U ⊆ Set.range V) (hL : L ≤ q) :
    Test q f V l := by
  intro w hw hm hf hl
  have he : (𝔼 x, if Bohr U (eps L) x then 0 else w x) ≤ eps L := by
    refine (expect_le_expect ?_).trans (hl.trans (eps_antitone hL))
    intro x _
    by_cases ht : Bohr U (eps L) x
    · rw [if_pos ht]
      split
      · exact le_rfl
      · exact hw _
    · have hx : ¬Bohr V (eps q) x := by
        intro h
        apply ht
        intro i
        obtain ⟨j,hj⟩ := hUV (Set.mem_range_self i)
        rw [← hj]
        exact (h j).trans (eps_antitone hL)
      rw [if_neg hx,if_neg ht]
  obtain ⟨α,hα⟩ := h w hw hm hf he
  exact ⟨α,(eps_antitone hL).trans hα⟩

lemma skew_rate (hL : 2 ≤ L) (hr : r ≤ 2^L) :
    32*((r+1:ℝ)*eps (12*L)) ≤ eps (4*L+1) := by
  have hr' : (r:ℝ)+1 ≤ 2^(L+1) := by
    rw [pow_succ,mul_two]
    exact add_le_add (by exact_mod_cast hr) (one_le_pow₀ (by norm_num))
  have hh : 32*((r:ℝ)+1) ≤ 2^(5+(L+1)) := by
    rw [pow_add]
    have he : (32:ℝ) = 2^5 := by norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left hr' (by positivity)
  rw [← mul_assoc]
  calc
    _ ≤ (2:ℝ)^(5+(L+1)) * eps (12*L) :=
      mul_le_mul_of_nonneg_right hh (by unfold eps; positivity)
    _ ≤ (2:ℝ)^(5+(L+1)) * eps (5+(L+1)+(4*L+1)) :=
      mul_le_mul_of_nonneg_left (eps_antitone (by omega)) (by positivity)
    _ = _ := shift_bits _ _

lemma anchor_rate (hL : 2 ≤ L) (hr : r ≤ 2^L) :
    eps (4*L+1) + 2*eps (12*L) + 16*((r+1:ℝ)*eps (12*L)) ≤ (eps L)^4 := by
  have h₁ : (eps L)^4 = 2*eps (4*L+1) := by
    rw [eps,eps,one_div,one_div,inv_pow,← pow_mul,pow_succ,mul_comm 4 L]
    field_simp
  have h₂ : 0 ≤ (r:ℝ) * eps (12*L) := by unfold eps;positivity
  have h₃ : 0 ≤ eps (12*L) := by unfold eps;positivity
  rw [h₁]
  linarith only [skew_rate hL hr,h₂,h₃]

lemma reciprocal_close (hu : Contains U A b) (hL : 2 ≤ L)
    (hd : d ≤ 2^L) (hr : r ≤ 2^L) {z t s : ZMod p}
    (hz : Bohr U (eps (5*(25*(12*L)))) z)
    (hh : hot U (25*(12*L)) (skew A b) s t) :
    ‖chi (skew A b z) (t-s)-1‖ ≤ 1/2 := by
  have hx := ProductKernel.box_shift (n := 25*(12*L)) (by omega)
    (hd.trans (Nat.pow_le_pow_right (by decide) (by omega))) hh hz
  have hy := (chi_center_le _ _).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have h₁ := reciprocal (t := t) (s := s) hu
    (hz.mono (eps_antitone (show 12*L ≤ 5*(25*(12*L)) by omega)))
  have h₂ : eps (4*L+1) ≤ 1/4 :=
    (eps_antitone (by omega : 2 ≤ 4*L+1)).trans (by norm_num [eps])
  linarith only [h₁,hy,(skew_rate hL hr).trans h₂]

theorem image (hL : 2 ≤ L) (hd : d ≤ 2^L) (hr : r ≤ 2^L)
    (hf : Bdd f) (hu : Contains U A b) (h : Test L f U (left A b)) :
    (univ.filter (Bohr U (eps (5*(25*(12*L))))) |>.image (skew A b)).card ≤
      2^((25*(12*L)+2)*d+2*(4*L+1+1)) := by
  let w := ProductKernel.kernel U (12*L)
  have hw : Kernel U (12*L) (25*(12*L)) w :=
    ProductKernel.good_kernel (by omega)
      (hd.trans (Nat.pow_le_pow_right (by decide) (by omega))) _
  have ht : (𝔼 y, if Bohr U (eps L) y then 0 else w y) ≤ eps L := by
    refine (expect_le_expect ?_).trans (hw.leakage.trans (eps_antitone (by omega)))
    intro y _
    by_cases hy : Bohr U (eps (12*L)) y
    · rw [if_pos hy,if_pos (hy.mono (eps_antitone (by omega)))]
    · rw [if_neg hy]
      split
      · exact (hw.pos _).le
      · exact le_rfl
  obtain ⟨α,hα⟩ := h w (fun i => (hw.pos i).le) hw.mean hw.fourier ht
  have he := Weyl.quadratic hf (fun i => (hw.pos i).le) hw.mean (left A b) α
    (show 0 < eps L by unfold eps;positivity) hα
  have he' : (eps L)^4 ≤ 𝔼 t, 𝔼 s, w t*w s*‖response A b w t s‖ := by
    simpa only [response,comm,mul_assoc] using he
  obtain ⟨s,hs⟩ := anchor hu hw (anchor_rate hL hr) he'
  refine image_count hw hs _ ?_
  intro a ha t hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact reciprocal_close hu hL hd hr (mem_filter.mp hz).2 hh

end Skew
#print axioms Skew.image
end Cyclic.Orders.NearFour.Exact
end
