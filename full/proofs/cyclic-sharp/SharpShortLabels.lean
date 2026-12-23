import SharpShortConcentration
import GowersOrthogonality

/-! Uniform control over all possible frequency sets, including sets
chosen after fixing the translate. Finiteness is used only to choose
how fine a grid suffices, never in the output rank or density. -/

noncomputable section
namespace Cyclic.Sharp.Mesh
open Finset MeasureTheory
open scoped Classical BigOperators
set_option autoImplicit false
variable {d t : ℕ}

def shifted (p : ℕ) [NeZero p] (u : CubeArgs 2 d) (a : GridPair p d) : TorusPair d :=
  fun i => u.1 i + embed p d (a i)

def flag (S : Set (TorusPair d)) (x : CubeArgs 2 d) : ℝ :=
  S.indicator (fun _ => 1) x.1

lemma flag_integrable {S : Set (TorusPair d)} (hS : MeasurableSet S) :
    Integrable (flag S) (cubeMeasure 2 d) := by
  have he : flag S = (Prod.fst ⁻¹' S : Set (CubeArgs 2 d)).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [flag,Set.indicator]
  rw [he]
  exact (integrable_const _).indicator (measurable_fst hS)

lemma flag_mean {S : Set (TorusPair d)} (hS : MeasurableSet S) :
    (∫ x, flag S x ∂cubeMeasure 2 d) = (steps 2 d).real S := by
  rw [integral_prod _ (flag_integrable hS)]
  simp only [flag,integral_const,probReal_univ,one_smul]
  exact integral_indicator_one hS

lemma flag_grid (p : ℕ) [NeZero p] (u : CubeArgs 2 d) (S : Set (TorusPair d)) :
    avg p (flag S) u = Cube.pr (fun a => shifted p u a ∈ S) := by
  rw [Gowers.pr_expect,avg,← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro a _
  have h (x : Grid p d) : flag S (u + embedArgs p 2 d (a,x)) =
      if shifted p u a ∈ S then (1:ℝ) else 0 := by
    change S.indicator (fun _ => (1:ℝ)) (shifted p u a) = _
    rw [Set.indicator_apply]
  simp only [h,Fintype.expect_const]

theorem finite_family {I : Type} [Fintype I] (S : I → Set (TorusPair d))
    (hs : ∀ i, MeasurableSet (S i)) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∃ D : CubeArgs 2 d → ℝ, Integrable D (cubeMeasure 2 d) ∧ (∀ u, 0 ≤ D u) ∧
        (∫ u, D u ∂cubeMeasure 2 d) ≤ η ∧
        ∀ u i, Cube.pr (fun a => shifted p u a ∈ S i) ≤ (steps 2 d).real (S i) + D u := by
  let δ := η / (Fintype.card I + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose N hN using fun i => concentration (flag_integrable (hs i)) hδ
  refine ⟨univ.sup N,?_⟩
  intro p _ hp
  let e (i : I) (u : CubeArgs 2 d) := |avg p (flag (S i)) u - ∫ v, flag (S i) v ∂cubeMeasure 2 d|
  have hi (i) : Integrable (e i) (cubeMeasure 2 d) :=
    avg_error_integrable (flag_integrable (hs i)) p
  have hn (u i) : 0 ≤ e i u := abs_nonneg _
  refine ⟨fun u => ∑ i, e i u,integrable_finsetSum _ (fun i _ => hi i),
    fun u => sum_nonneg fun i _ => hn u i,?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    refine (sum_le_sum (s := univ) (fun i _ => hN i p
      ((le_sup (f := N) (mem_univ i)).trans hp))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card I + 1 : ℝ) * δ = η := mul_div_cancel₀ _ (by positivity)
    linarith only [h,hδ]
  · intro u i
    have h := (le_abs_self _).trans (show e i u ≤ ∑ j, e j u from
      single_le_sum (f := fun j => e j u) (fun j _ => hn u j) (mem_univ i))
    rw [flag_grid,flag_mean (hs i)] at h
    exact sub_le_iff_le_add'.mp h

theorem label_control (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (hE : MeasurableSet {a | E a}) (hγ : Measurable γ) (hfin : (Set.range γ).Finite)
    {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∃ D : CubeArgs 2 d → ℝ, Integrable D (cubeMeasure 2 d) ∧ (∀ u, 0 ≤ D u) ∧
        (∫ u, D u ∂cubeMeasure 2 d) ≤ η ∧
        ∀ u (W : Finset (Z t)), Cube.pr (fun a => E (shifted p u a) ∧ γ (shifted p u a) ∈ W) ≤
          (steps 2 d).real {a | E a ∧ γ a ∈ W} + D u := by
  let A := hfin.toFinset
  let I := ↥A.powerset
  let S := fun i : I => {a | E a ∧ γ a ∈ i.val}
  have hs (i : I) : MeasurableSet (S i) := hE.inter (hγ i.val.finite_toSet.measurableSet)
  obtain ⟨N,hN⟩ := finite_family S hs he
  refine ⟨N,?_⟩
  intro p _ hp
  obtain ⟨D,hi,hn,hm,h⟩ := hN p hp
  refine ⟨D,hi,hn,hm,?_⟩
  intro u W
  let i : I := ⟨W ∩ A, mem_powerset.mpr inter_subset_right⟩
  have hW : S i = {a | E a ∧ γ a ∈ W} := by
    ext a
    have hmem : γ a ∈ A := hfin.mem_toFinset.mpr (Set.mem_range_self _)
    simp [S,i,hmem]
  have hh := h u i
  rw [hW] at hh
  exact hh

#print axioms flag_grid
#print axioms label_control
end Cyclic.Sharp.Mesh
end
