import OrdersCoordVariableFreeze
import OrdersCoordVariableSplit

/-! Metric laws from a variable assignment at the vertices. Probabilities
are taken separately for each split axis and each permutation. A single
retained label controls all supports up to the current order. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Propagate Variable
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem metric_laws (k j a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ {η : ℝ}, eps L ≤ η →
      ∀ (S : Finset (Domain p a b → ℝ)), S.card ≤ 2^L → (∀ f ∈ S, NP j L f) →
      ∀ (g : Domain p a b → ℝ) (F : Params k (Domain p a b) → Word k → Domain p a b → ℝ),
      (∀ c w, F c w ∈ S) →
      pr (fun c => ¬alt (fun w => g (slot w c)) = ∑ w, F c w (slot w c)) ≤ η →
      MetricLaws (npBalls _ (j-1) (L^C)) (L^C) (moment F) j (C*η) := by
  obtain ⟨s,_,hs⟩ := split_pattern k j a b hj he
  obtain ⟨t,_,ht⟩ := perm_pattern k j a b hj he
  have r := Rate.self.mul (Rate.const (2^k))
  have hb : Rate (bits k) := Rate.self.add (r.add (r.add r))
  obtain ⟨c,hc,hcost⟩ := (hb.pow s).add (hb.pow t)
  let C := max c 4
  refine ⟨C,hc.trans (le_max_left _ _),?_⟩
  intro L hL
  have hle := bits_le k L
  have hbudget : bits k L ^ s + bits k L ^ t ≤ L^C :=
    (hcost L hL).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  obtain ⟨P,hP⟩ := hs _ (hL.trans hle)
  obtain ⟨R,hR⟩ := ht _ (hL.trans hle)
  refine ⟨max P R,?_⟩
  intro p inst hp η hη S hS hnp g F hF hv
  have hf (c w) := (hnp _ (hF c w)).mono hle
  let label := fun (c : Params k (Domain p a b)) (w : Word k) => (⟨F c w,hF c w⟩ : ↥S)
  have hl (x y) (hxy : label x = label y) : F x = F y :=
    funext fun w => congrArg Subtype.val (congrFun hxy w)
  let : Nonempty ↥S := ⟨label (0,0) ∅⟩
  have hsize := label_size hS k
  have herr : 4*η ≤ (C:ℝ)*η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ C from le_max_right _ _))
      ((eps_pos L).le.trans hη)
  constructor
  · intro i
    refine (pr_mono ?_).trans ((freeze_split hsize hη (g := g) hv label hl i).trans herr)
    intro z hz h
    apply hz
    intro u hu
    have htest := hP ((le_max_left _ _).trans hp) i _ _ _ (hf _) (hf _) (hf _) h u hu
    exact split_mono htest ((Nat.le_add_right _ _).trans hbudget)
  intro σ
  refine (pr_mono ?_).trans ((freeze_perm hsize hη (g := g) hv label hl σ).trans herr)
  intro z hz h
  apply hz
  intro u hu
  have htest := hR ((le_max_right _ _).trans hp) σ _ _ (hf _) (hf _) h u hu
  exact near_mono htest ((Nat.le_add_left _ _).trans hbudget)

#print axioms metric_laws
end Cyclic.Orders.Agreement
