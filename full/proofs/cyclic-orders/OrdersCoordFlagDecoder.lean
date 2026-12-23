import OrdersFlagBoxDefs
import OrdersCoordDecoder

/-! Extend a single readout on a family of quotient orbits to their
entire product. The metric is the finite supremum metric, with no
dependence on the number of factors. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Gowers
open scoped NNReal
set_option autoImplicit false
variable {p k B R n : ℕ} {f : ZMod p → ℂ}

structure GlobalObservation (k B R n : ℕ) (f : ZMod p → ℂ) : Prop where
  witness : ∃ b ≤ R, ∃ (d : Fin b → ℕ) (G : ∀ i, Nil.Model (d i))
    (g : ∀ i, ℤ → Nil.Vec (d i)),
    (∀ i, d i ≤ B ∧ (G i).step ≤ k ∧ (G i).PresentationHeight B ∧
        (G i).Rationality B ∧ (G i).Curve (g i)) ∧
    ∃ F : (∀ i, (G i).Space) → ℂ, Bdd F ∧ LipschitzWith (2^n) F ∧
      ∀ x : ZMod p, F (fun i => (G i).project (g i x.val)) = f x

private theorem extend_component {X I : Type} [PseudoMetricSpace X] (u : I → X) (v : I → ℝ)
    (h : ∀ i j, |v i - v j| ≤ (2:ℝ)^n * dist (u i) (u j)) :
    ∃ g : X → ℝ, (∀ i, g (u i) = v i) ∧ ∀ x y, |g x - g y| ≤ (2:ℝ)^n * dist x y := by
  have hf : Function.FactorsThrough v u := by
    intro i j hij
    have he := h i j
    simp only [hij,dist_self,mul_zero,abs_nonpos_iff] at he
    exact sub_eq_zero.mp he
  let g := Function.extend u v (fun _ => 0)
  have hg (i : I) : g (u i) = v i := hf.extend_apply _ i
  have hl : LipschitzOnWith (2^n) g (Set.range u) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hg,hg,Real.dist_eq]
    simpa using h i j
  obtain ⟨G,hG,he⟩ := hl.extend_real
  refine ⟨G,fun i => (he (Set.mem_range_self i)).symm.trans (hg i),fun x y => ?_⟩
  simpa only [Real.dist_eq,NNReal.coe_pow,NNReal.coe_ofNat] using hG.dist_le_mul x y

theorem extend_joint {X I : Type} [PseudoMetricSpace X] (u : I → X) {v : I → ℂ}
    (hv : Bdd v) (h : ∀ i j, ‖v i - v j‖ ≤ (2:ℝ)^n * dist (u i) (u j)) :
    ∃ F : X → ℂ, Bdd F ∧ LipschitzWith (2^(n+1)) F ∧ ∀ i, F (u i) = v i := by
  obtain ⟨a,ha,ha'⟩ := extend_component u (fun i => (v i).re)
    (fun i j => (Complex.abs_re_le_norm _).trans (h i j))
  obtain ⟨b,hb,hb'⟩ := extend_component u (fun i => (v i).im)
    (fun i j => (Complex.abs_im_le_norm _).trans (h i j))
  let g : X → ℂ := fun x => ⟨a x,b x⟩
  refine ⟨fun x => Nil.clip (g x),fun _ => Nil.norm_clip _,?_,?_⟩
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm_sub,NNReal.coe_pow,NNReal.coe_ofNat,pow_succ',mul_assoc,two_mul]
    exact (Nil.clip_contract _ _).trans
      ((Complex.norm_le_abs_re_add_abs_im (g x-g y)).trans (add_le_add (ha' x y) (hb' x y)))
  intro i
  have he : g (u i) = v i := Complex.ext (ha i) (hb i)
  simp only [he,Nil.clip_eq (hv i)]

theorem global_observation (hf : Bdd f) (ho : Observation k B R n f) :
    GlobalObservation k B R (n+2) f := by
  obtain ⟨b,hb,d,G,g,hdata,h⟩ := ho 0
  let u : ZMod p → ∀ i, (G i).Space := fun x i => (G i).project (g i x.val)
  have hu (x y) : ‖f x - f y‖ ≤ (2:ℝ)^n * dist (u x) (u y) := by
    simpa only [add_zero] using h x y _ dist_nonneg (fun i => dist_le_pi_dist (u x) (u y) i)
  obtain ⟨F,hF,hL,he⟩ := extend_joint u hf hu
  exact ⟨b,hb,d,G,g,hdata,F,hF,hL.weaken (pow_le_pow_right₀ (by norm_num) (by omega)),he⟩

#print axioms extend_joint
#print axioms global_observation
end Cyclic.Orders.Flag
