import OrdersPartnersFlatPieces

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open Finset MeasureTheory Filter Topology
open Sharp (Torus haar rationalMass)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
open Toral (mixed finiteHaar)
open scoped Toral.FiniteFactor

variable (s M : ℕ) [NeZero M] (A : Frame G N r) (F : G.Readout)

lemma mixed_continuous (hf : ∀ y, ‖F y‖ ≤ 1) :
    Continuous (fun z : (Vec d × Vec d) × (Vertex s → G.Space) =>
      mixed ((haar r).prod (finiteHaar (ZMod M))) s (test A F z.1 z.2)) := by
  simp only [mixed_pieces _ _ _ _ hf,Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun h _ =>
    (continuous_finsetSum _ fun x _ => piece_continuous A F h x).div_const _).div_const _

lemma integral_average {Y I : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype I] (μ : Measure Y) [IsFiniteMeasure μ]
    (f : Y → I → ℂ) (hf : ∀ i, Continuous (fun y => f y i)) :
    (∫ y, 𝔼 i, f y i ∂μ) = 𝔼 i, ∫ y, f y i ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ =>
    (hf i).integrable_of_hasCompactSupport (.of_compactSpace _))]

theorem integral_mixed (p : Vec d × Vec d) (hf : ∀ y, ‖F y‖ ≤ 1) :
    (∫ q, mixed ((haar r).prod (finiteHaar (ZMod M))) s (test A F p q) ∂G.haarCubes s) =
      (↑(𝔼 h : Fin s → ZMod M, 𝔼 x, if wGood h x then (1:ℝ) else 0):ℂ) * G.meanCube s F := by
  have hc (h : Fin s → ZMod M) :
      Continuous (fun q => 𝔼 x, piece A F p q h x) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun x _ => piece_continuous_q A F p h x).div_const _
  simp only [mixed_pieces A F p _ hf]
  rw [integral_average _ _ hc,Complex.ofReal_expect,expect_mul]
  refine expect_congr rfl fun h _ => ?_
  rw [integral_average _ _ (piece_continuous_q A F p h),Complex.ofReal_expect,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [integral_piece]
  split <;> simp

omit [NeZero M] in
lemma test_mass (p : Vec d × Vec d) (q : Vertex s → G.Space)
    (w : Vertex s) (n : ZMod M) (W : Submodule ℚ (VecQ r)) :
    rationalMass (fun z => test A F p q w (z,n)) W ≤
      rationalMass (fun z => F (A.action.act z
        (G.leftAction (p.1 + (n.val:ℝ) • p.2) (q w)))) W := by
  by_cases hn : 4*n.val < M
  · simp only [test,hn,if_true,le_refl]
  simp only [test,hn,if_false,rationalMass]
  simp only [Sharp.coeff_integral,mul_zero,MeasureTheory.integral_zero,norm_zero,
    zero_pow (by decide : 2 ≠ 0),tsum_zero]
  exact tsum_nonneg fun _ => sq_nonneg _

#print axioms mixed_continuous
#print axioms integral_mixed
#print axioms test_mass

end Cyclic.Orders.Nil.Flat
end
