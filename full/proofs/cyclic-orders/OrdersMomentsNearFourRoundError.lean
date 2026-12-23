import OrdersMomentsNearFourRoundGrid

/-! The rounding errors are bounded uniformly. On four inputs whose
alternating sum is a small vector modulo periods, the unrounded
discrepancy minus those errors has bounded integer coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace SnapGrid

namespace Grid
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  [Fintype J] {π : E →+ G} {h : ℕ}

def residue (t : ℝ) := t - round t

lemma residue_bound (t : ℝ) : |residue t| ≤ 1/2 := abs_sub_round _

lemma residue_four (a b c d : ℝ) :
    |residue a - residue b - (residue c - residue d)| ≤ 2 := by
  have h₁ := (abs_sub (residue a) (residue b)).trans (add_le_add (residue_bound a) (residue_bound b))
  have h₂ := (abs_sub (residue c) (residue d)).trans (add_le_add (residue_bound c) (residue_bound d))
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

lemma int_residue {a b c d t : ℝ} {m : ℤ} (hm : a-b-(c-d)-t = (m:ℝ)) :
    ∃ n : ℤ, t - (residue a - residue b - (residue c - residue d)) = n := by
  refine ⟨round a - round b - (round c - round d) - m,?_⟩
  simp only [Int.cast_sub,residue]
  linarith only [hm]

variable (P : Grid π J (width h))

def error (x : E) : E := ∑ i, residue (P.read i x) • P.atom i

def decode (z : J → ℤ) : E := ∑ i, (z i:ℝ) • P.atom i

lemma error_le (x : E) : ‖P.error x‖ ≤ Fintype.card J := by
  refine (norm_sum_le _ _).trans ?_
  have h₁ (i) : ‖residue (P.read i x) • P.atom i‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ ((residue_bound _).trans (by norm_num)) (norm_nonneg _) (P.small _)
  simpa using sum_le_sum (s := univ) (fun i _ => h₁ i)

lemma digit {a b c d z : E} (hz : ‖z‖ ≤ 16) (hπ : π (a-b-(c-d)-z) = 0) (j : J) :
    ∃ n : ℤ, P.read j z -
      (residue (P.read j a) - residue (P.read j b) -
        (residue (P.read j c) - residue (P.read j d))) = n ∧ |n| ≤ (2:ℤ)^(4*h+6) := by
  obtain ⟨m,hm⟩ := P.periodic _ hπ j
  simp only [map_sub] at hm
  obtain ⟨n,hn⟩ := int_residue hm
  refine ⟨n,hn,?_⟩
  have ht := (P.bound j z).trans (mul_le_mul_of_nonneg_left hz
    (by unfold width; positivity))
  have he : |(n:ℝ)| ≤ 2^(4*h+6) := by
    rw [← hn]
    refine (abs_sub _ _).trans ((add_le_add ht (residue_four _ _ _ _)).trans ?_)
    unfold width
    rw [pow_add,pow_add]
    have ho : 1 ≤ (2:ℝ)^(4*h) := one_le_pow₀ (by norm_num)
    linarith only [ho]
  exact_mod_cast he

theorem four {a b c d z : E} (hz : ‖z‖ ≤ 16) (hπ : π (a-b-(c-d)-z) = 0) :
    ∃ v : J → ℤ, (∀ j, |v j| ≤ (2:ℤ)^(4*h+6)) ∧
      z - (P.error a - P.error b - (P.error c - P.error d)) = P.decode v := by
  choose v hv he using P.digit hz hπ
  refine ⟨v,he,?_⟩
  unfold error decode
  simp only [← hv,sub_smul,sum_sub_distrib,P.synth]

end Grid
#print axioms Grid.four
end SnapGrid
end Cyclic.Orders.NearFour.Metric
end
