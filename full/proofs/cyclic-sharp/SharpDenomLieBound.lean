import SharpDenomLieBoundFormula

/-! On an ordered degree-three model a bound on the structure constants
controls unit commutators by M + d M². -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Vertical
open scoped Classical BigOperators commutatorElement
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

namespace LieBound

variable {M D : ℕ}

lemma rat_abs {x : ℝ} (h : Model.RatHeight M x) : |x| ≤ (M:ℝ) := by
  obtain ⟨q,rfl,hn,_⟩ := h
  rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
  apply (div_le_self (abs_nonneg _) (show 1 ≤ (q.den:ℝ) by exact_mod_cast q.den_pos)).trans
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr hn

lemma double_bracket (i j k l : Fin d) :
    lieCoord G (axis i 1) (lieCoord G (axis j 1) (axis k 1)) l =
      ∑ u, G.bracket j k u * G.bracket i u l := by
  rw [← unit_expansion (lieCoord G (axis j 1) (axis k 1)),map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,lieCoord_axis]

lemma double_bound (hd : d ≤ D) (h : G.Rationality M) (i j k l : Fin d) :
    |lieCoord G (axis i 1) (lieCoord G (axis j 1) (axis k 1)) l| ≤
      (D:ℝ) * M * M := by
  rw [double_bracket]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, (M:ℝ) * M := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [abs_mul]
      exact mul_le_mul (rat_abs (h j k u)) (rat_abs (h i u l)) (abs_nonneg _) (by positivity)
    _ = (d:ℝ) * (M * (M:ℝ)) := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (D:ℝ) * M * M := by
      rw [mul_assoc (D:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

theorem explicit (hd : d ≤ D) (h : G.Rationality M) :
    G.PresentationHeight (M + D*M*M) := by
  intro i j k
  have h₁ := double_bound G hd h i i j k
  have h₂ := double_bound G hd h j i j k
  have h₃ := rat_abs (h i j k)
  have he := group_of_lie G i j
  dsimp only at he
  rw [he,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    lieCoord_axis G i j k,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  linarith only [h₁,h₂,h₃]

end LieBound

theorem presentation_bound (D M : ℕ) :
    ∃ B : ℕ, ∀ {d : ℕ}, d ≤ D → ∀ G : Model d, G.Rationality M → G.PresentationHeight B :=
  ⟨M + D*M*M,fun {_} hd G h => LieBound.explicit G hd h⟩

#print axioms LieBound.explicit
#print axioms presentation_bound
end Cyclic.Sharp.Obstruction
end
