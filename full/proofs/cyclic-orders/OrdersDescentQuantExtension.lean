import OrdersQuantDefs

/-! Extending a real decoder from a set of representatives costs no
Lipschitz factor. In the complex case one additional bit suffices. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open scoped Classical
set_option autoImplicit false
variable {d B : ℕ} {ι : Type} {L : ℝ} (G : Model d)

theorem extend_real_unit (ψ : ι → Vec d) (g : ι → ℝ)
    (hL : 0 ≤ L) (ha : ∀ i, |g i| ≤ 1)
    (hf : ∀ i j, |g i - g j| ≤ L * G.dist (ψ i) (ψ j)) :
    ∃ F, G.Decoder 1 L F ∧ ∀ i, F (ψ i) = (g i:ℂ) := by
  let p := fun i => G.project (ψ i)
  have he : Function.FactorsThrough g p := by
    intro i j h
    have hh := hf i j
    simp [G.dist_zero (G.project_eq.mp h)] at hh
    exact sub_eq_zero.mp hh
  let f := Function.extend p g (fun _ => 0)
  have hfp (i : ι) : f (p i) = g i := he.extend_apply _ i
  have hl : LipschitzOnWith ⟨L,hL⟩ f (Set.range p) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hfp,hfp,Real.dist_eq]
    exact hf i j
  obtain ⟨u,hu,hue⟩ := hl.extend_real
  refine ⟨fun x => clip (u (G.project x)),⟨fun _ => norm_clip _,?_⟩,?_⟩
  · intro x y
    refine (clip_contract _ _).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    exact hu.dist_le_mul _ _
  · intro i
    have hp : u (G.project (ψ i)) = g i := (hue (Set.mem_range_self i)).symm.trans (hfp i)
    simp only [hp]
    exact clip_eq (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha i)

theorem extend_complex_bits (ψ : ι → Vec d) (f : ι → ℂ)
    (ha : ∀ i, ‖f i‖ ≤ 1)
    (hf : ∀ i j, ‖f i - f j‖ ≤ (2:ℝ)^B * G.dist (ψ i) (ψ j)) :
    ∃ F, G.Decoder 1 (2^(B+1)) F ∧ ∀ i, F (ψ i) = f i := by
  obtain ⟨F,hF,hagree⟩ := G.extend_decoder ψ f (by positivity : 0 ≤ (2:ℝ)^B) ha hf
  refine ⟨F,⟨hF.1,fun x y => (hF.2 x y).trans ?_⟩,hagree⟩
  rw [_root_.pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : Real.sqrt 2 ≤ 2) (by positivity)) (G.dist_nonneg _ _)

#print axioms extend_real_unit
#print axioms extend_complex_bits
end Cyclic.Orders.Nil.Model
end
