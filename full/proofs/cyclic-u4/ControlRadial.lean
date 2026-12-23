import ControlRadialCompact

/-!
# One-sided radial position for a uniform family of subspaces

Maximize a finite sum of quadratic evaluations on the compact feasible
set. Replacing the maps by the projections through a factor increases
every evaluation, hence preserves the whole form by polarization.
The positive identity term makes the optimizing factor invertible.
-/
noncomputable section
namespace Cyclic.Control
open Module Finset
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false

namespace Radial
variable {ι κ E F : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma form_unique (b : OrthonormalBasis κ ℝ E) (A D : E →ₗ[ℝ] F)
    (h : ∀ i, ‖A (b i)‖^2 = ‖D (b i)‖^2)
    (h' : ∀ i j, ‖A (b i + b j)‖^2 = ‖D (b i + b j)‖^2) :
    ∀ x, ‖A x‖^2 = ‖D x‖^2 := by
  have he (i j : κ) : ⟪A (b i), A (b j)⟫ = ⟪D (b i), D (b j)⟫ := by
    have hs := h' i j
    rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,h i,h j] at hs
    linarith
  intro x
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← b.sum_repr x]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,he]

lemma mass_unique (b : OrthonormalBasis κ ℝ E) (B C : Family ι E)
    (h : ∀ i, mass B (b i) = mass C (b i))
    (h' : ∀ i j, mass B (b i + b j) = mass C (b i + b j)) :
    ∀ x, mass B x = mass C x := by
  have hs (A : Family ι E) (x : E) : ‖stack A 0 x‖^2 = mass A x := by simp [stack_norm]
  have he := form_unique b (stack B 0) (stack C 0)
    (by simp only [hs,h,implies_true]) (by simp only [hs,h',implies_true])
  simpa only [hs] using he

variable [FiniteDimensional ℝ E] {V : ι → Submodule ℝ E} {α β : ℝ}

/-- A maximizer from which no simultaneous strict improvement is possible. -/
lemma maximal (hα : 0 ≤ α) (hβ : α < β) (hd : Density V α) :
    ∃ B, Feasible V β 1 B ∧ ∀ C, Feasible V β 1 C →
      (∀ x, mass B x ≤ mass C x) → ∀ x, mass B x = mass C x := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let pairs := fun p : Fin (finrank ℝ E) × Fin (finrank ℝ E) => b p.1 + b p.2
  let s := univ.image b ∪ univ.image pairs
  have hc : Continuous (fun B : Family ι E => ∑ x ∈ s, mass B x) :=
    continuous_finsetSum s (fun x _ => mass_continuous x)
  obtain ⟨B,hB,hmax⟩ := (feasible_compact hα hβ hd).exists_isMaxOn
    ⟨0,feasible_zero V β⟩ hc.continuousOn
  refine ⟨B,hB,fun C hC hle => ?_⟩
  have h : ∀ x ∈ s, mass B x ≤ mass C x := fun x _ => hle x
  have he := (sum_eq_sum_iff_of_le h).mp ((sum_le_sum h).antisymm (hmax hC))
  exact mass_unique b B C
    (fun i => he _ (mem_union_left _ (mem_image_of_mem b (mem_univ i))))
    (fun i j => he _ (mem_union_right _ (mem_image_of_mem pairs (mem_univ (i,j)))))

lemma normalize (hα : 0 ≤ α) (hβ : α < β) (hd : Density V α) :
    ∃ A : E →ₗ[ℝ] E, Function.Surjective A ∧
      ∀ x, β * ‖A x‖^2 = ‖x‖^2 + mass (update V A) x := by
  have hb := hα.trans_lt hβ
  obtain ⟨B,hB,hmax⟩ := maximal hα hβ hd
  obtain ⟨A,ha⟩ := factor B 1 hb
  have hm := hmax _ (update_feasible hb hB ha) (improve_mass hb hB ha)
  refine ⟨A,LinearMap.surjective_of_injective ?_,fun x => ?_⟩
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have he := ha x
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,one_pow,one_mul] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [mass_nonneg B x,sq_nonneg ‖x‖]))
  rw [ha,one_pow,one_mul,hm]

#print axioms maximal
#print axioms normalize
end Radial

/-- The one-sided projection bound used for the three-term rank estimate.
The same transformation is used at every index, including repeats. -/
theorem radial {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : ι → Submodule ℝ E) {α β : ℝ} (hα : 0 ≤ α) (hβ : α < β)
    (h : ∀ U : Submodule ℝ E, (𝔼 i, (finrank ℝ ↥(V i ⊓ U) : ℝ)) ≤ α * finrank ℝ U) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ x : E,
      (𝔼 i, ‖((V i).map T.toLinearMap).starProjection x‖^2) ≤ β * ‖x‖^2 := by
  obtain ⟨A,ha,he⟩ := Radial.normalize hα hβ (V := V) h
  obtain ⟨T,ht⟩ := Radial.image_regular A ha
  refine ⟨T,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := ha x
  rw [he]
  simp only [ht,Radial.mass,Radial.update_apply]
  exact le_add_of_nonneg_left (sq_nonneg _)

#print axioms radial
end Cyclic.Control
