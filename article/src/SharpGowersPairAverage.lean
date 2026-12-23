import SharpGowersPair
import SharpPartnersRare
import SharpDescentBalanceCompact

/-!
Average the exact correlation identity over shifts. The positive cutoff
depends on the supremum norm of the original readout, so there is no
normalization assumption in the pure-mode statement.
-/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical MeasureTheory Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d}

lemma mean_sq_le [NeZero p] (f : ZMod p → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 h, ‖Gowers.autocorr f h‖ := by
  have he := congrArg norm (Gowers.hat_autocorr f 0)
  simp [Gowers.hat,Gowers.chi] at he
  exact he.ge.trans (RCLike.norm_expect_le (K := ℂ))

lemma corr_bound [NeZero p] (g : Cycle G p) (F : Regular.Readout G) (h : ZMod p) :
    ‖Gowers.autocorr (Regular.pull G g.rep F) h‖ ≤ ‖F‖^2 := by
  unfold Gowers.autocorr
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply le_trans (b := 𝔼 _x : ZMod p, ‖F‖^2)
  · refine expect_le_expect fun x _ => ?_
    rw [norm_mul,Complex.norm_conj,sq]
    exact mul_le_mul (F.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · exact le_of_eq (Fintype.expect_const _)

lemma norm_mean_small [NeZero p] (g : Cycle G p) (F : Regular.Readout G)
    {ε : ℝ} (hε : 0 < ε) (good : ZMod p → Prop)
    (hbad : (𝔼 h, if good h then (0:ℝ) else 1) ≤ ε^2/(1+‖F‖^2))
    (hgood : ∀ h, good h → ‖Gowers.autocorr (Regular.pull G g.rep F) h‖ ≤ ε^2/(1+‖F‖^2)) :
    ‖g.mean F‖ ≤ ε := by
  let δ := ε^2/(1+‖F‖^2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : ‖g.mean F‖^2 ≤ ε^2 := by
    apply le_trans (mean_sq_le (Regular.pull G g.rep F))
    apply le_trans (b := 𝔼 h, (δ + ‖F‖^2 * (if good h then (0:ℝ) else 1)))
    · refine expect_le_expect fun h _ => ?_
      by_cases hh : good h
      · rw [if_pos hh,mul_zero,add_zero]
        exact hgood _ hh
      · rw [if_neg hh,mul_one]
        exact (corr_bound g F h).trans (le_add_of_nonneg_left hd.le)
    rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hbad (sq_nonneg _)) _)
    change δ + ‖F‖^2 * δ ≤ ε^2
    rw [← one_add_mul]
    exact (mul_div_cancel₀ _ (by positivity : 1+‖F‖^2 ≠ 0)).le
  nlinarith

theorem pure_small (G : Model d) (hk : k=2 ∨ k=3) (hd : degree G k)
    (hlo : DegreeDistributed (k-1)) : PureSmall G k := by
  intro l hl F hf ε hε
  obtain ⟨D,H,hH,ι,hι,K,hK,hzero,hread⟩ := pair_model G hk hd hl F hf
  have hδ : 0 < ε^2/(1+‖F‖^2) := by positivity
  obtain ⟨S,N,hS⟩ := distributed_compact (hlo H hH) hK hδ
  obtain ⟨T,P,hT⟩ := pair_rare hι S hδ
  refine ⟨T,max N P,?_⟩
  intro p _ hp hP g hg
  refine norm_mean_small g F hε (fun h => Avoid S (ι g h.val).path)
    (hT p ((le_max_right _ _).trans hP) g hg) (fun h hh => ?_)
  obtain ⟨R,hR,he⟩ := hread g h
  have hc := hS p hp ((le_max_left _ _).trans hP) (ι g h.val) hh R hR
  rw [hzero R hR,sub_zero] at hc
  simp only [Cycle.mean,he] at hc
  exact hc

#print axioms norm_mean_small
#print axioms pure_small
end Cyclic.Sharp.Balance
end
