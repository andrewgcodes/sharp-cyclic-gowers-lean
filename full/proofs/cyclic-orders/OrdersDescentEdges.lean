import OrdersDescentEdgeRefresh

/-! Global promotion along a central torus. Each axis costs at most
the number of its edges times the uniform bound for one residual.
No restriction on the filtration level of the central action is imposed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory Finset
open Cyclic.Sharp (Torus Z haar eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {a k d t : ℕ} {G : Model d} (A : Central G t) (F : G.Readout)
attribute [local instance] Noise.vertexBorel Noise.edgeBorel cubeBorel

def cutMean (S : Finset (Fin a)) : ℂ :=
  ∫ z, A.translated F (maskOn S z) ∂edgeHaar a t

lemma cut_none (a : ℕ) : A.cutMean F (∅ : Finset (Fin a)) = G.meanCube a F := by
  simp only [cutMean,translated,maskOn,sum_empty,A.zero,integral_const,probReal_univ,one_smul]
  rfl

lemma cut_all (a : ℕ) : A.cutMean F (univ : Finset (Fin a)) = A.edgeMean a F := rfl

theorem cut_insert (hF : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n₀ n₁ v, ‖G.meanCube k (A.edgeResidual F n₀ n₁ v)‖ ≤ ε^(2^k))
    {i : Fin (k+1)} {S : Finset (Fin (k+1))} (hi : i ∉ S) :
    ‖A.cutMean F S - A.cutMean F (insert i S)‖ ≤ (2:ℝ)^k * ε := by
  have hc := A.translated_cont F (k+1)
  have h₁ : Integrable (fun z => A.translated F (maskOn S z)) (edgeHaar (k+1) t) :=
    (hc.comp (maskOn_cont _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (Function.uncurry (fun z u => A.translated F (along i (maskOn S z) u)))
      ((edgeHaar (k+1) t).prod (vertexHaar k t)) :=
    (hc.comp (along_cont _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₃ : Integrable (fun z =>
      ∫ u, A.translated F (along i (maskOn S z) u) ∂vertexHaar k t) (edgeHaar (k+1) t) :=
    h₂.integral_prod_left
  rw [cutMean,cutMean,integrate_refresh hi _ hc,← integral_sub h₁ h₃]
  refine (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun z => A.one_axis F hF he h i (maskOn S z))).trans_eq ?_
  rw [probReal_univ, mul_one]

theorem edge_telescoping (k : ℕ) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n₀ n₁ v, ‖G.meanCube k (A.edgeResidual F n₀ n₁ v)‖ ≤ ε^(2^k)) :
    ‖G.meanCube (k+1) F - A.edgeMean (k+1) F‖ ≤
      ((k+1 : ℕ):ℝ) * ((2:ℝ)^k * ε) := by
  suffices ∀ S : Finset (Fin (k+1)), ‖G.meanCube (k+1) F - A.cutMean F S‖ ≤
      (S.card:ℝ) * ((2:ℝ)^k * ε) by
    simpa only [cut_all,card_univ,Fintype.card_fin] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [cut_none]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A.cutMean F S) _).trans
      (add_le_add ih (A.cut_insert F hF he h hi))

theorem edge_promote (hk : 1 ≤ k) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (h₀ : eps n ≤ ‖G.meanCube (k+1) F‖)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ((k+1 : ℕ):ℝ) * ((2:ℝ)^k * ε) ≤ eps n / 2)
    (h : ∀ n₀ n₁ v, ‖G.meanCube k (A.edgeResidual F n₀ n₁ v)‖ ≤ ε^(2^k)) :
    ∃ χ : Z t, eps (3*n) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ := by
  have hd := (A.edge_telescoping k F hF he h).trans he'
  have h₁ : eps (n+1) ≤ ‖A.edgeMean (k+1) F‖ := by
    have hs : eps (n+1) = eps n/2 := by rw [eps,eps,pow_succ,div_div]
    linarith only [norm_sub_norm_le (G.meanCube (k+1) F) (A.edgeMean (k+1) F),hd,hs,h₀]
  obtain ⟨χ,hχ⟩ := A.edge_select_sq (by omega : 2 ≤ k+1) F hF (by unfold eps; positivity) h₁
  refine ⟨χ,le_trans ?_ hχ⟩
  rw [eps,eps,div_pow,one_pow,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms edge_telescoping
#print axioms edge_promote
end Cyclic.Orders.Nil.Central
end
