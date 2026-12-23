import OrdersTorusDefs
import SharpShortConcentration
import GowersOrthogonality
import Mathlib.MeasureTheory.Integral.Average

/-! Simultaneous quadrature for arbitrary measurable events on tuples
of torus points. The extra independent base point in the cube measure
is integrated out, leaving just the shifts of the grid. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp
open scoped Classical ENNReal BigOperators
set_option autoImplicit false
variable {J d : ℕ}

namespace Sampling

def flag (S : Set (Args J (Torus d))) (x : CubeArgs J d) : ℝ :=
  S.indicator (fun _ => 1) x.1

lemma flag_int {S : Set (Args J (Torus d))} (hs : MeasurableSet S) :
    Integrable (flag S) (cubeMeasure J d) := by
  have he : flag S = (Prod.fst ⁻¹' S : Set (CubeArgs J d)).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [flag,Set.indicator]
  rw [he]
  exact (integrable_const _).indicator (measurable_fst hs)

lemma flag_integral {S : Set (Args J (Torus d))} (hs : MeasurableSet S) :
    (∫ x, flag S x ∂cubeMeasure J d) = (law (haar d) J).real S := by
  rw [integral_prod _ (flag_int hs)]
  simp only [flag,integral_const,probReal_univ,one_smul]
  exact integral_indicator_one hs

lemma flag_sample (S : Set (Args J (Torus d))) (p : ℕ) [NeZero p] (x : CubeArgs J d) :
    Mesh.avg p (flag S) x = Cube.pr (fun a => chunk (embed p d) x.1 a ∈ S) := by
  rw [Gowers.pr_expect,Mesh.avg,← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro a _
  have h (y : Grid p d) : flag S (x + embedArgs p J d (a,y)) =
      if chunk (embed p d) x.1 a ∈ S then (1:ℝ) else 0 := by
    change S.indicator (fun _ => (1:ℝ)) (chunk (embed p d) x.1 a) = _
    rw [Set.indicator_apply]
  simp only [h,Fintype.expect_const]

theorem sample_grids {I : Type} [Fintype I] (S : I → Set (Args J (Torus d)))
    (hs : ∀ i, MeasurableSet (S i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p → ∃ t : Args J (Torus d),
      ∀ j, |Cube.pr (fun a => chunk (embed p d) t a ∈ S j) -
        (law (haar d) J).real (S j)| ≤ ε := by
  let δ := ε / ((Fintype.card I:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose N hN using fun i => Mesh.concentration (flag_int (hs i)) hδ
  refine ⟨univ.sup N,?_⟩
  intro p _ hp
  let err (i : I) (x : CubeArgs J d) :=
    |Mesh.avg p (flag (S i)) x - ∫ v, flag (S i) v ∂cubeMeasure J d|
  have hi (i) : Integrable (err i) (cubeMeasure J d) :=
    Mesh.avg_error_integrable (flag_int (hs i)) p
  have he (i) : (∫ x, err i x ∂cubeMeasure J d) ≤ δ :=
    hN i p ((le_sup (f := N) (mem_univ i)).trans hp)
  have ht : (∫ x, ∑ i, err i x ∂cubeMeasure J d) ≤ ε := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h : ((Fintype.card I:ℝ)+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [h,hδ]
  obtain ⟨x,hx⟩ := exists_le_integral (integrable_finsetSum univ (fun i _ => hi i))
  refine ⟨x.1,?_⟩
  intro i
  rw [← flag_sample _ _ x,← flag_integral (hs i)]
  exact (single_le_sum (f := fun j => err j x) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans (hx.trans ht)

end Sampling

theorem samples_haar (d : ℕ) : Samples (haar d) := by
  intro J I _ S hs ε hε
  obtain ⟨N,hN⟩ := Sampling.sample_grids S hs hε
  obtain ⟨t,ht⟩ := hN (N+1) (Nat.le_succ _)
  exact ⟨Grid (N+1) d,inferInstance,inferInstance,embed (N+1) d,t,ht⟩

#print axioms Sampling.sample_grids
#print axioms samples_haar
end Cyclic.Orders.Toral
end
