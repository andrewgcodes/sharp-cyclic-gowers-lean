import OrdersGowersBalanceLower
import OrdersCoordPair
import GowersFourier

/-! A finite set of paired tests controls all the autocorrelations
outside a small set of shifts. The cutoff accounts for the possibly
large norm of the original continuous readout. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open MeasureTheory Finset UnitAddTorus
open Sharp (Ext Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d} {χ : Z d} {F : G.Readout}

lemma mean_sq_le [NeZero p] (f : ZMod p → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 h, ‖Gowers.autocorr f h‖ := by
  have he := congrArg norm (Gowers.hat_autocorr f 0)
  simp [Gowers.hat,Gowers.chi] at he
  exact he.ge.trans (RCLike.norm_expect_le (K := ℂ))

lemma corr_bound [NeZero p] (g : Cycle G p) (F : G.Readout) (h : ZMod p) :
    ‖Gowers.autocorr (Regular.pull G g.rep F) h‖ ≤ ‖F‖^2 := by
  unfold Gowers.autocorr
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply le_trans (b := 𝔼 _x : ZMod p, ‖F‖^2)
  · refine expect_le_expect fun x _ => ?_
    rw [norm_mul,Complex.norm_conj,sq]
    exact mul_le_mul (F.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · exact le_of_eq (Fintype.expect_const _)

lemma norm_mean_small [NeZero p] (g : Cycle G p) (F : G.Readout)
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


lemma paired_mean [NeZero p] (g : Cycle G p) (F : G.Readout) (h : ZMod p) :
    (g.pair h.val).mean ((paired G F).curry (g.x h.val)) =
      Gowers.autocorr (Regular.pull G g.rep F) h := by
  apply expect_congr rfl
  intro x _
  rw [paired_apply,g.pair_rep_snd,Int.cast_natCast,ZMod.natCast_zmod_val,
    Cycle.rep,g.pair_fst]
  rfl

def RarePairHits (G : Model d) : Prop :=
  ∀ S : Finset (Test (Pair.H G)), ∀ ε : ℝ, 0 < ε →
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path →
        (𝔼 h : ZMod p, if Avoid S (g.pair (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε

theorem active_higher (hs : G.step = k+1) (hk : 1 ≤ k) (ih : AtStep k) (hr : RarePairHits G)
    (F : G.Readout) (hχ : Active G χ) : Accurate (G.topAction.mode F χ) := by
  intro ε hε
  let R := G.topAction.mode F χ
  have hδ : 0 < ε^2/(1+‖R‖^2) := by positivity
  obtain ⟨S,N,hS⟩ := paired_uniform hs hk ih F hχ hδ
  obtain ⟨T,P,hT⟩ := hr S _ hδ
  refine ⟨T,max N P,?_⟩
  intro p _ hp hP g hg
  rw [active_mean F hχ,sub_zero]
  refine norm_mean_small g R hε (fun h => Avoid S (g.pair h.val).path)
    (hT p ((le_max_right _ _).trans hP) g hg) (fun h hh => ?_)
  have he := hS p hp ((le_max_left _ _).trans hP) (g.pair h.val) hh _ (g.x_mem h.val)
  rwa [paired_mean] at he

theorem of_rare (hr : ∀ {d} (G : Model d), RarePairHits G) (k : ℕ) : AtStep k := by
  induction k with
  | zero => exact fun G hs => distributed_zero hs
  | succ k ih =>
    intro d G hs
    apply modes_suffice
    intro F χ
    by_cases ha : Active G χ
    · cases k with
      | zero => exact active_first hs F ha
      | succ k => exact active_higher hs (Nat.succ_pos k) ih (hr G) F ha
    exact fixed_accurate hs ih (inactive_mode G F ha)

#print axioms paired_mean
#print axioms active_higher
#print axioms of_rare

end Cyclic.Orders.Nil.Balance
end
