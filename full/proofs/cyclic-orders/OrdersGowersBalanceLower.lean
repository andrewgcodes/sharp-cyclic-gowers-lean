import OrdersGowersBalanceFirst
import OrdersDenomBalance

/-! Readouts fixed by the terminal layer have the required distribution
by induction. Apply a finite net on the original paired space so that a
single finite set of tests works for every reduced shift representative. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open MeasureTheory Finset UnitAddTorus
open Sharp (Ext Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d} {χ : Z d} {F : G.Readout}

def AtStep (k : ℕ) := ∀ {d : ℕ} (G : Model d), G.step = k → Distributed G

theorem fixed_accurate (hs : G.step = k+1) (ih : AtStep k) (hf : FixedTop G F) :
    Accurate F := by
  unfold FixedTop at hf
  rw [hs] at hf
  obtain ⟨e,H,hH,π,hπ,f,_,he,hmean,ht⟩ := truncate_readout G k F hf
  have hint : (∫ x, f x ∂H.haar) = ∫ y, F y ∂G.haar := by
    have hm := integral_map hπ.preserving.measurable.aemeasurable
      (f.continuous.aestronglyMeasurable (μ := G.haar.map hπ.induced))
    rw [hπ.preserving.map_eq] at hm
    simpa only [he] using hm
  intro ε hε
  obtain ⟨S,P,hS⟩ := ih H hH f ε hε
  obtain ⟨T,hT⟩ := ht S
  refine ⟨T,P,?_⟩
  intro p _ hp hm g hg
  rw [← hmean g,← hint]
  exact hS p hp hm _ (hT g hg)

theorem paired_uniform (hs : G.step = k+1) (hk : 1 ≤ k) (ih : AtStep k)
    (F : G.Readout) (hχ : Active G χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Test (Pair.H G))) (P : ℕ),
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle (Pair.H G) p, Avoid S g.path →
      ∀ a ∈ Set.Icc (0 : Vec d) 1,
        ‖g.mean ((paired G (G.topAction.mode F χ)).curry a)‖ ≤ ε := by
  let f := (paired G (G.topAction.mode F χ)).curry
  let K := f '' Set.Icc (0 : Vec d) 1
  have hc : IsCompact K := isCompact_Icc.image f.continuous
  have hA : ∀ R ∈ K, Accurate R := by
    rintro _ ⟨a,_,rfl⟩
    exact fixed_accurate (Pair.H_step G |>.trans hs) ih (paired_fixed F χ a)
  obtain ⟨S,P,hS⟩ := accurate_compact hA hc hε
  refine ⟨S,P,?_⟩
  intro p _ hp hm g hg a ha
  have h := hS p hp hm g hg _ (Set.mem_image_of_mem f ha)
  have hz : (∫ x, f a x ∂(Pair.H G).haar) = 0 := paired_zero (by omega) F hχ a
  rwa [hz,sub_zero] at h

theorem modes_suffice (h : ∀ (F : G.Readout) (χ : Z d), Accurate (G.topAction.mode F χ)) :
    Distributed G := by
  intro F
  change Accurate F
  apply Accurate.approx
  intro ε hε
  obtain ⟨S,c,he⟩ := G.topAction.approx_modes_dist F ε hε
  refine ⟨_,?_,he⟩
  exact Accurate.sum S _ (fun χ _ => (h F χ).smul (c χ))

#print axioms fixed_accurate
#print axioms paired_uniform
#print axioms modes_suffice

end Cyclic.Orders.Nil.Balance
end
