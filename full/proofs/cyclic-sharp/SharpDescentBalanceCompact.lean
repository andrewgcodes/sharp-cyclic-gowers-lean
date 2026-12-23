import SharpDescentBalanceDefs

/-! Uniform distribution over arbitrary compact families of continuous
readouts, with one finite list of tests and one lower threshold. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Finset
open scoped BigOperators Classical
set_option autoImplicit false

variable {d p : ℕ} {G : Model d} {F F' : Regular.Readout G}

def Controls (F : Regular.Readout G) (ε : ℝ) (T : Finset (Test G)) (P : ℕ) :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ∀ g : Cycle G p, Avoid T g.path → ‖g.mean F - ∫ y, F y ∂G.haar‖ ≤ ε

def Accurate (F : Regular.Readout G) :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : Finset (Test G)) (P : ℕ), Controls F ε T P

lemma Avoid.of_subset {T U : Finset (Test G)} {g : ℤ → Vec d}
    (h : Avoid U g) (hT : T ⊆ U) : Avoid T g :=
  fun L hL => h L (hT hL)

lemma readout_integrable (F : Regular.Readout G) : Integrable F G.haar :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Cycle.mean_close [NeZero p] (g : Cycle G p) (F F' : Regular.Readout G) :
    ‖g.mean F - g.mean F'‖ ≤ dist F F' := by
  rw [Cycle.mean,Cycle.mean,← expect_sub_distrib]
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro x _
  rw [← dist_eq_norm_sub]
  exact ContinuousMap.dist_apply_le_dist _

lemma haar_close (F F' : Regular.Readout G) :
    ‖(∫ y, F y ∂G.haar) - ∫ y, F' y ∂G.haar‖ ≤ dist F F' := by
  rw [← integral_sub (readout_integrable F) (readout_integrable F')]
  have he (y : G.Space) : ‖F y - F' y‖ ≤ dist F F' := by
    rw [← dist_eq_norm_sub]
    exact ContinuousMap.dist_apply_le_dist _
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := G.haar) (Filter.Eventually.of_forall he)

lemma Controls.near {T : Finset (Test G)} {P : ℕ} {ε : ℝ}
    (h : Controls F' (ε/3) T P) (hd : dist F F' ≤ ε/3) : Controls F ε T P := by
  intro p _ hp hP g hg
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g.mean F') _).trans
  apply le_trans (add_le_add (g.mean_close F F')
    (norm_sub_le_norm_sub_add_norm_sub _ (∫ y, F' y ∂G.haar) _))
  have ht := haar_close F' F
  rw [dist_comm] at ht
  linarith only [hd,ht,h p hp hP g hg]

theorem distributed_finset (h : Distributed G) (U : Finset (Regular.Readout G)) {ε : ℝ}
    (hε : 0 < ε) : ∃ (T : Finset (Test G)) (P : ℕ), ∀ F ∈ U, Controls F ε T P := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,0,by simp⟩
  | @insert F U _ ih =>
    obtain ⟨A,N,ha⟩ := h F ε hε
    obtain ⟨B,M,hb⟩ := ih
    refine ⟨A ∪ B,max N M,?_⟩
    intro F' hF p _ hp hP g hg
    rcases mem_insert.mp hF with rfl|h'
    · exact ha p hp ((le_max_left _ _).trans hP) g (hg.of_subset subset_union_left)
    · exact hb F' h' p hp ((le_max_right _ _).trans hP) g (hg.of_subset subset_union_right)

theorem distributed_compact (h : Distributed G) {K : Set (Regular.Readout G)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path → ∀ F ∈ K, ‖g.mean F - ∫ y, F y ∂G.haar‖ ≤ ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨U,_,hf,hcover⟩ := hK.finite_cover_balls he
  obtain ⟨T,P,ht⟩ := distributed_finset h hf.toFinset he
  refine ⟨T,P,?_⟩
  intro p _ hp hP g hg F hF
  obtain ⟨F',hF',hd⟩ := Set.mem_iUnion₂.mp (hcover hF)
  exact (ht F' (hf.mem_toFinset.mpr hF')).near (Metric.mem_ball.mp hd).le p hp hP g hg

#print axioms distributed_compact

end Cyclic.Sharp.Balance
