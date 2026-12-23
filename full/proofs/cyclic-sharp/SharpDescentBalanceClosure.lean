import SharpDescentBalanceCompact

/-! Stability under complex linear combinations and uniform limits. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {F F' : Regular.Readout G}

lemma Cycle.mean_add [NeZero p] (g : Cycle G p) (F F' : Regular.Readout G) :
    g.mean (F+F') = g.mean F + g.mean F' := by
  simp only [Cycle.mean,ContinuousMap.add_apply,expect_add_distrib]

lemma Cycle.mean_smul [NeZero p] (g : Cycle G p) (c : ℂ) (F : Regular.Readout G) :
    g.mean (c • F) = c * g.mean F := by
  simp only [Cycle.mean,ContinuousMap.smul_apply,smul_eq_mul,mul_expect]

lemma Accurate.zero (G : Model d) : Accurate (0 : Regular.Readout G) := by
  intro ε hε
  refine ⟨∅,0,?_⟩
  intro p _ _ _ _ _
  simpa [Cycle.mean] using hε.le

lemma Accurate.add (h : Accurate F) (h' : Accurate F') : Accurate (F+F') := by
  intro ε hε
  obtain ⟨T,P,hT⟩ := h (ε/2) (half_pos hε)
  obtain ⟨U,Q,hU⟩ := h' (ε/2) (half_pos hε)
  refine ⟨T ∪ U,max P Q,?_⟩
  intro p _ hp hP g hg
  have ht := hT p hp ((le_max_left _ _).trans hP) g (hg.of_subset subset_union_left)
  have hu := hU p hp ((le_max_right _ _).trans hP) g (hg.of_subset subset_union_right)
  simp only [Cycle.mean_add,ContinuousMap.add_apply,
    integral_add (readout_integrable F) (readout_integrable F')]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add ht hu).trans_eq (add_halves ε))

lemma Accurate.smul (h : Accurate F) (c : ℂ) : Accurate (c • F) := by
  intro ε hε
  obtain ⟨T,P,hT⟩ := h (ε/(‖c‖+1)) (by positivity)
  refine ⟨T,P,?_⟩
  intro p _ hp hP g hg
  simp only [Cycle.mean_smul,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,
    ← mul_sub,norm_mul]
  have hh := (le_div_iff₀' (by positivity : 0 < ‖c‖ + 1)).mp (hT p hp hP g hg)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans hh

lemma Accurate.sum {ι : Type} (s : Finset ι) (f : ι → Regular.Readout G)
    (h : ∀ i ∈ s, Accurate (f i)) : Accurate (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero G
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Accurate.approx (h : ∀ ε : ℝ, 0 < ε → ∃ F' : Regular.Readout G,
    Accurate F' ∧ dist F F' ≤ ε) : Accurate F := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨F',hf',hd⟩ := h _ he
  obtain ⟨T,P,hT⟩ := hf' _ he
  exact ⟨T,P,hT.near hd⟩

#print axioms Accurate.approx
#print axioms Accurate.sum

end Cyclic.Sharp.Balance
