import OrdersRecloseRound

/-! If every integral dual test in the tube takes
integral values on a discrepancy, it differs from a genuine
integer point by a bounded vector in the exact real kernel.
The bound is independent of the size of the real map. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)


open Sharp (eps)

theorem tube_round (k A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {d : ℕ}, d ≤ A*t^k → ∀ n : ℕ,
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (χ : Vec d →ₗ[ℝ] V) (x : Vec d),
      (∀ k, Tube χ (eps n) k → ∃ m : ℤ, k x = m) →
      ∃ u : Vec d, χ u = 0 ∧ ‖u‖ ≤ d*2^(C*t^2+n) ∧ integral (x-u) := by
  obtain ⟨C,hC,h⟩ := Flag.seysen k A hA
  refine ⟨C,hC,?_⟩
  intro t ht d hd n V _ _ _ χ x hx
  let B := (2:ℝ)^(C*t^2+n)
  have hB : 0 < B := by unfold B;positivity
  have hK : (2:ℝ)^(C*t^2) ≤ eps n * B := by
    unfold B
    rw [eps,pow_add]
    apply le_of_eq
    field_simp
  obtain ⟨M,hM⟩ := graph_scale χ B
  obtain ⟨b,c,hb,hc,he,_,hv,_⟩ := h t ht hd (grid χ M) (graph_finite χ M) (graph_rank χ M)
  have hm : graph χ M x ∈ Submodule.span ℝ (grid χ M : Set (Vec d × V)) := by
    rw [graph_span]
    exact ⟨x,rfl⟩
  refine round_kernel χ hB.le (fun i => (b i).1) (c (graph χ M x))
    (fun i => (grid_mem χ M (hb i)).1) ?_ ?_
  · intro i
    by_cases hl : ‖b i‖ ≤ B
    · exact Or.inr ⟨hM _ (hb i) hl,(norm_fst_le _).trans hl⟩
    let l := (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ).comp c
    refine Or.inl (hx (l.comp (graph χ M)) (tube_of_long χ M hB hK l
      (fun y hy => hc y hy i) ?_))
    intro y
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hl) (abs_nonneg _)).trans (hv i y)
  · have hz := congrArg Prod.fst (he _ hm)
    simp only [Prod.fst_sum,Prod.smul_fst] at hz
    exact hz

#print axioms tube_round

end Cyclic.Orders.Joint.Reclose
end
