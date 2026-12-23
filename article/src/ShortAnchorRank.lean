import ShortControl

/-! A rank argument for selecting independent-list anchors.
Maximize expected rank minus one tenth per selected label. Every
possible extra anchor can increase expected rank by at most a tenth.
This gives a uniform bound for each test label, even when the second
label has a nonuniform law. -/

noncomputable section
open Finset Module
open scoped Classical
namespace Cyclic.Short.Anchor
set_option autoImplicit false

variable {X Y : Type} [Fintype Y] {d : ℕ}
variable (v : X → Y → Set (Fin d → ℚ))

def space (E : Finset X) (y : Y) :=
  Submodule.span ℚ {u | ∃ x ∈ E, u ∈ v x y}

def covers (E : Finset X) (x : X) (y : Y) : Prop := ∀ u ∈ v x y, u ∈ space v E y

def rk (E : Finset X) (y : Y) : ℝ := finrank ℚ (space v E y)

omit [Fintype Y] in
theorem rk_le (E : Finset X) (y : Y) : rk v E y ≤ d := by
  apply Nat.cast_le.mpr
  simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using (space v E y).finrank_le

omit [Fintype Y] in
theorem rank_step (E : Finset X) (x : X) (y : Y) :
    rk v E y + (@ite ℝ (¬ covers v E x y) (Classical.propDecidable _) 1 0) ≤ rk v (insert x E) y := by
  have hsub : space v E y ≤ space v (insert x E) y := by
    apply Submodule.span_mono
    rintro u ⟨a,ha,hu⟩
    exact ⟨a,mem_insert_of_mem ha,hu⟩
  split
  · rename_i he
    have hlt : space v E y < space v (insert x E) y := by
      apply lt_of_le_not_ge hsub
      intro h
      exact he (fun u hu => h (Submodule.subset_span ⟨x,mem_insert_self _ _,hu⟩))
    have hl : finrank ℚ (space v E y) + 1 ≤ finrank ℚ (space v (insert x E) y) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    unfold rk
    exact_mod_cast hl
  · rw [add_zero]
    exact Nat.cast_le.mpr (Submodule.finrank_mono hsub)

def score (p : Law Y) (E : Finset X) : ℝ := p.avg (rk v E) - (E.card : ℝ) / 10

theorem select [Fintype X] (p : Law Y) :
    ∃ E : Finset X, E.card ≤ 10*d ∧ ∀ x, 9/10 ≤ p.probability (covers v E x) := by
  obtain ⟨E,_,hmax⟩ := Finset.exists_max_image univ (score v p) univ_nonempty
  have h₀ := hmax ∅ (mem_univ _)
  have he : 0 ≤ p.avg (rk v ∅) := p.le_avg fun _ _ => Nat.cast_nonneg _
  have hle : p.avg (rk v E) ≤ d := p.avg_of_le fun y _ => rk_le v E y
  refine ⟨E,?_,?_⟩
  · unfold score at h₀
    rw [card_empty,Nat.cast_zero] at h₀
    have h : (E.card : ℝ) ≤ 10*d := by linarith
    exact_mod_cast h
  intro x
  have h := hmax (insert x E) (mem_univ _)
  unfold score at h
  have hcard : ((insert x E).card : ℝ) ≤ E.card + 1 := by exact_mod_cast card_insert_le x E
  have hstep : p.avg (rk v E) + p.probability (fun y => ¬ covers v E x y) ≤
      p.avg (rk v (insert x E)) := by
    rw [Law.probability, ← Law.avg_add]
    exact p.avg_mono fun y _ => rank_step v E x y
  rw [Law.prob_not] at hstep
  linarith

#print axioms select

end Cyclic.Short.Anchor
end
