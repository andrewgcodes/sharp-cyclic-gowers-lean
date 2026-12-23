import SharpNetworkRank

/-! # Weighted additive quadruples

Coordinate projections of the support are injective. After trimming the
four products separately, averaging over one more sample yields a single
band with many additive quadruples. Balog–Szemerédi–Gowers and integer
weak PFR then give rank and mass bounds independent of the label type. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace Quad
variable {ι : Type} [Fintype ι] {d n : ℕ} {lab : ι → Z d} {w : ι → ℝ} {t : ℝ}

open Cube (len len_pos)

lemma cutoff (hn : 2 ≤ n) : 6 * eps (3*n) ≤ eps n := by
  have h : (6:ℝ) ≤ 2^(2*n) := (show (6:ℝ) ≤ 2^3 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold eps
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 3*n = 2*n+n by omega,pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma energy_cost : eps (3*n)^14 = 1/(2:ℝ)^(42*n) := by
  rw [eps,div_pow,one_pow,← pow_mul,show 3*n*14 = 42*n by ring]

lemma mass_cost : eps (71361*n) ≤ eps (3*n)^6 / (2:ℝ)^(31220*n) := by
  unfold eps
  rw [div_pow,one_pow,← pow_mul,div_div,← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Data.retain {f : Four ι → ℝ} (h : Data lab w f) (hn : 2 ≤ n)
    (hh : eps n ≤ ∑ x, f x) :
    ∃ W ⊆ univ.image lab, rank W ≤ 71361*n ∧
      eps (71361*n) ≤ ∑ i, if lab i ∈ W then w i else 0 := by
  have ht : 0 < eps (3*n) := by unfold eps; positivity
  have h₁ : eps (3*n) ≤ 1 := div_le_one_of_le₀
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  obtain ⟨A,hA,ha,he,hW⟩ := h.band_energy ht h₁ ((cutoff hn).trans hh)
  rw [energy_cost,one_div,inv_mul_eq_div] at he
  obtain ⟨W,hw,hr,hs⟩ := from_energy hn ha he
  refine ⟨W,hw.trans hA,hr,?_⟩
  apply le_of_mul_le_mul_left _ (len_pos ha)
  apply le_trans _ (hW W hw)
  calc
    _ ≤ len A * (eps (3*n)^6 / (2:ℝ)^(31220*n)) :=
      mul_le_mul_of_nonneg_left mass_cost (len_pos ha).le
    _ = len A / (2:ℝ)^(31220*n) * eps (3*n)^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (pow_nonneg ht.le _)

end Quad

theorem weighted : Weighted := by
  refine ⟨71361,?_⟩
  intro ι _ d n hn lab w ν hi hw ht hv he hmass h₁ h₂ h₃ h₄
  let f := fun x : Quad.Four ι => ν x.1 x.2.1 x.2.2.1 x.2.2.2
  have h : Quad.Data lab w f :=
    ⟨hi,hw,ht,fun _ => hv _ _ _ _,fun _ => he _ _ _ _,
      fun _ => h₁ _ _ _ _,fun _ => h₂ _ _ _ _,fun _ => h₃ _ _ _ _,fun _ => h₄ _ _ _ _⟩
  exact h.retain hn (by simpa only [Quad.Four,Fintype.sum_prod_type,f] using hmass)

#print axioms weighted

end Cyclic.Sharp
end
