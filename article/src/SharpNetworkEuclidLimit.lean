import SharpNetworkEuclidGrid

/-! Concentration on each sufficiently fine grid forces the Euclidean
dimension bound. The subspace may vary freely with the mesh. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset Filter MeasureTheory
open scoped Classical Pointwise BigOperators Topology
set_option autoImplicit false
variable {d n R m : ℕ}

variable {p : E d → ℝ}

lemma cap_data (hp : ∀ x, 0 ≤ p x) (hs : sum1 p R m ≤ 2) :
    Quad.Data (fun i : Index d R m => i.val) (pointWeight p R m)
      (fun x => quadWeight p R m x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  refine ⟨Subtype.val_injective,point_nn hp,?_,fun _ => quad_nn hp _ _ _ _,
    fun _ => quad_relation _ _ _ _,?_,?_,?_,?_⟩
  · rw [point_total]; linarith
  · rintro ⟨i,j,k,l⟩
    exact (quad_cap hp i j k l).trans ((min_le_left _ _).trans (min_le_left _ _))
  · rintro ⟨i,j,k,l⟩
    exact (quad_cap hp i j k l).trans ((min_le_left _ _).trans (min_le_right _ _))
  · rintro ⟨i,j,k,l⟩
    exact (quad_cap hp i j k l).trans ((min_le_right _ _).trans (min_le_left _ _))
  · rintro ⟨i,j,k,l⟩
    exact (quad_cap hp i j k l).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem grid_concentration (hn : 2 ≤ n) (hp : ∀ x, 0 ≤ p x) (hs : sum1 p R m ≤ 2)
    (hs' : eps n / 2 ≤ sum3 p R m)
    (hzero : ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0) :
    ∃ W ⊆ tile d R m, rank W ≤ 214083*n ∧
      eps (214083*n) ≤ ∑ i : Index d R m, if i.val ∈ W then pointWeight p R m i else 0 := by
  have ht : eps (n+4) ≤ ∑ i, ∑ j, ∑ k, ∑ l, quadWeight p R m i j k l := by
    rw [quad_total hp hzero,show eps (n+4) = eps n / 2 / 8 by
      unfold eps
      rw [pow_add,div_div,div_div]
      congr 1
      ring]
    exact div_le_div_of_nonneg_right hs' (by norm_num)
  have h := cap_data hp hs
  obtain ⟨W,hW,hr,he⟩ := h.retain (by omega : 2 ≤ n+4) (by
    simp only [Quad.Four,Fintype.sum_prod_type]
    exact ht)
  have hi : 71361*(n+4) ≤ 214083*n := by omega
  refine ⟨W,?_,hr.trans hi,le_trans ?_ he⟩
  · intro i h'
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hW h')
    exact j.property
  · exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(71361*(n+4)))
      (pow_le_pow_right₀ (by norm_num) hi)

lemma grid_sum {W : Finset (Z d)} (hW : W ⊆ tile d R m) :
    (∑ i : Index d R m, if i.val ∈ W then pointWeight p R m i else 0) =
      ∑ i ∈ W, p (mesh m i) / (2 * (m:ℝ)^d) := by
  apply (sum_finset_coe (fun i => if i ∈ W then p (mesh m i) / (2 * (m:ℝ)^d) else 0)
    (tile d R m)).trans
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hW]

/-- The mass on any proper rational subspace is bounded by a constant
times the mesh size. The constant is independent of the subspace. -/
theorem proper_mass {B : ℝ} (hb : 0 ≤ B) (hp : ∀ x, p x ≤ B)
    (hm : 0 < m) {W : Finset (Z d)} (hw : W ⊆ tile d R m) (hr : rank W < d) :
    (m:ℝ) * (∑ i : Index d R m, if i.val ∈ W then pointWeight p R m i else 0) ≤
      (2*(R:ℝ)+3)^d * B / 2 := by
  have hc : (W.card:ℝ) * m ≤ (2*(R:ℝ)+3)^d * (m:ℝ)^d := by
    exact_mod_cast grid_count hm hw hr
  rw [grid_sum hw,← sum_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h₁ : (∑ i ∈ W, p (mesh m i)) ≤ W.card * B :=
    (sum_le_sum (s := W) (fun i _ => hp (mesh m i))).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h₃ := mul_le_mul_of_nonneg_right hc hb
  linarith only [h₂,h₃]

theorem of_quadrature (h : Quadrature) : Rank := by
  refine ⟨214083,?_⟩
  intro d n hn p hc hs hp hmass he
  obtain ⟨R,h₁,h₃,h₀⟩ := h p hc hs hp
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support hs
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound (x : E d) : p x ≤ B := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact hB _)
  have htotal : ∀ᶠ m in atTop, sum1 p R m ≤ 2 :=
    h₁.eventually_le_const (by linarith)
  have hquad : ∀ᶠ m in atTop, eps n / 2 ≤ sum3 p R m := by
    have heps : 0 < eps n := by unfold eps; positivity
    exact h₃.eventually_const_le (by linarith)
  have heps : 0 < eps (214083*n) := by unfold eps; positivity
  have hf : ∀ᶠ m : ℕ in atTop, (2*(R:ℝ)+3)^d * B / 2 < (m:ℝ) * eps (214083*n) := by
    simp only [← div_lt_iff₀ heps]
    exact tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨m,hm,ht,hq,hsmall⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (htotal.and (hquad.and hf))).exists
  obtain ⟨W,hw,hr,hlo⟩ := grid_concentration hn hp ht hq (h₀ m hm)
  by_contra! hlt
  have hu := proper_mass hb hbound hm hw (hr.trans_lt hlt)
  exact hsmall.not_ge ((mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg m)).trans hu)

#print axioms grid_concentration
#print axioms proper_mass
#print axioms of_quadrature

end Cyclic.Sharp.Euclid
end
