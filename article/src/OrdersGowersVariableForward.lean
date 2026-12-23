import OrdersGowersVariableBudget

/-! From the split and permutation tests to a common top list.
The joint moment alphabet is counted before the prime is chosen.
All bounds on the exception multiply by constants independent of L. -/
noncomputable section
namespace Cyclic.Orders.Agreement.VariableStep
open Cube (pr values)
open Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j a b : ℕ}

theorem of_metric (hinput : Input k j a b) (hm : MetricMoments k j a b)
    (ha : VariableAssemble k j) : ForwardOne k j a b := by
  obtain ⟨u,_,laws⟩ := hinput
  obtain ⟨v,_,extract⟩ := hm
  obtain ⟨w,_,assemble⟩ := ha
  obtain ⟨C,hC,huc,hbudget⟩ := budget_rate k u v w
  refine ⟨C,by omega,?_⟩
  intro L hL
  have hn : 2 ≤ alphabetBits k L :=
    hL.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^k)).trans
      (Nat.le_add_left _ _))
  obtain ⟨P,hP⟩ := laws L hL
  obtain ⟨Q,hQ⟩ := extract (alphabetBits k L) hn
  refine ⟨max P Q,?_⟩
  intro p _ hp η he hη g hg
  have he' := (eps_pos L).le.trans he
  have hsmall : η < 1 := by
    have ht : (2:ℝ) ≤ C := by exact_mod_cast hC
    linarith [mul_le_mul_of_nonneg_right ht he']
  have hsum : η + v*(u*η) ≤ (C:ℝ)*η := by
    rw [← mul_assoc,← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast huc) he'
  have hv : (v:ℝ)*(u*η) ≤ 1 :=
    (le_add_of_nonneg_left he').trans (hsum.trans hη)
  obtain ⟨S,F,hs,hS,hF,hg'⟩ := realize hg hsmall
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  have hlaws := hP h₁ he S hs hS g F hF hg'
  obtain ⟨T,d,U,hd,ht,hU,hT,hc⟩ := hQ h₂ _ (npBalls_stable _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) he') hv _ (moment_card hs hF) hlaws
  let A := L^u
  let M := (alphabetBits k L)^v
  let R := budget k L A M
  have hR : L ≤ R ∧ A ≤ R ∧ M ≤ R ∧ M*A ≤ R := by unfold R budget; omega
  have hMr := hR.2.2.1
  have hf (c w) := hS _ (hF c w)
  have hthick : pr (fun c => ¬∀ i : Word k, i.card ≤ j →
      Thick (npBalls _ (j-1) R) R (IBox R U)
        (moment F i c - Moments.face i T c)) ≤ (v:ℝ)*(u*η) := by
    apply le_trans _ hc
    apply Cube.pr_mono
    intro c h h'
    exact h fun i hi => thick_weaken (h' i hi) hR.2.1 hMr hR.2.2.2
  obtain ⟨hchoice,hmix⟩ := assemble (hL.trans hR.1) (hd.trans hMr) g S F T U
    (hs.trans (Nat.pow_le_pow_right (by decide) hR.1)) (fun f h => (hS f h).mono hR.1)
    hF (ht.trans (Nat.pow_le_pow_right (by decide) hMr))
    (fun x => uses_model hf (hT x)) (fun i => uses_model hf (hU i)) hg' hthick
  exact ⟨T,hchoice.mono (hbudget L hL),hmix.mono (hbudget L hL) hsum⟩

#print axioms of_metric
end Cyclic.Orders.Agreement.VariableStep
end
