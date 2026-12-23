import OrdersPromoteNearFourGridRows

/-! Surjectivity on the retained coordinate block yields a small
correction matching all selected differences. The common kernel has
dimension at most the number of discarded coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical
set_option autoImplicit false
namespace Grid
variable {n d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Finset (Fin d)} {S : Grid n d → Prop} {σ : ℝ}
    (b : OrthonormalBasis (Fin d) ℝ E) {θ : Grid n d → E}
    (P : Probes S T) (hσ : 0 < σ)
    (ht : ∀ a, ‖θ a - σ • synth b a‖ ≤ σ / (8*((d:ℝ)+1)))

include hσ ht in
theorem estimate (v : T → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i : T, |rows P θ (synthOn b T v) i| ≤ R) :
    ‖synthOn b T v‖ ≤ 4*((d:ℝ)+1)*R/σ := by
  let Z := σ / (4*((d:ℝ)+1)) * ‖synthOn b T v‖
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h₁ : (Fintype.card T:ℝ) ≤ (d:ℝ)+1 := by
    rw [Fintype.card_coe]
    exact le_trans (by exact_mod_cast (by simpa using card_le_univ T : T.card ≤ d))
      (le_add_of_nonneg_right zero_le_one)
  have he : σ * ‖synthOn b T v‖ ≤ ((d:ℝ)+1)*(R + Z) := by
    calc
      _ ≤ σ * ∑ i, |v i| := mul_le_mul_of_nonneg_left (synthOn_norm b v) hσ.le
      _ ≤ ∑ _i : T, (R + Z) := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => (coordinate b P hσ ht v i).trans (add_le_add (hv i) le_rfl)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h₁ (add_nonneg hR hz)
  have he' : ((d:ℝ)+1)*Z = σ*‖synthOn b T v‖/4 := by unfold Z;field_simp
  rw [mul_add,he'] at he
  rw [le_div_iff₀ hσ]
  linarith only [he,mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1) hR]

include hσ ht in
theorem onto : Function.Surjective ((rows P θ).comp (synthOn b T)) := by
  rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have he := estimate b P hσ ht v (R := 0) le_rfl (fun i => by
    rw [show rows P θ (synthOn b T v) = 0 from hv]; simp)
  simp only [mul_zero,zero_div,norm_le_zero_iff] at he
  funext i
  rw [← synthOn_inner b i v,he,inner_zero_right,Pi.zero_apply]

include hσ ht in
theorem rank [FiniteDimensional ℝ E] :
    finrank ℝ (rows P θ).ker = d - T.card := by
  have hs : Function.Surjective (rows P θ) := by
    intro y
    obtain ⟨v,hv⟩ := onto b P hσ ht y
    exact ⟨synthOn b T v,hv⟩
  have h := (rows P θ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_coe,
    finrank_eq_card_basis b.toBasis,Fintype.card_fin] at h
  omega

end Grid

theorem grid_control : GridControl := by
  intro n d J _ E _ _ _ b σ hσ θ ht S hS
  obtain ⟨T,hT,⟨P⟩⟩ := Grid.probes hS
  refine ⟨(Grid.rows P θ).ker,by rw [Grid.rank b P hσ ht];exact hT,?_⟩
  intro x R hR hx
  obtain ⟨v,hv⟩ := Grid.onto b P hσ ht (Grid.rows P θ x)
  change Grid.rows P θ (Grid.synthOn b T v) = Grid.rows P θ x at hv
  refine ⟨x - Grid.synthOn b T v,?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hv,sub_self]
  rw [sub_sub_cancel]
  have h (i : T) : |Grid.rows P θ (Grid.synthOn b T v) i| ≤ 2*R := by
    rw [hv,Grid.rows_apply,inner_sub_left,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hx _ (P.left i)) (hx _ (P.right i)))
  exact (Grid.estimate b P hσ ht v (by positivity) h).trans_eq (by ring)

#print GridControl
#print axioms Grid.rank
#print axioms Grid.small_dimension
#print axioms grid_control
end Cyclic.Orders.NearFour.Metric
end
