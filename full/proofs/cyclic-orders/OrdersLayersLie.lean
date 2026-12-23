import OrdersShortBCHCentral
import OrdersCoordLayerMap

/-! The quadratic term of multiplication is natural under every
rational linear map intertwining the logarithmic products. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {H : Model e}

theorem bracket_ray (G : Model d) (x y : Vec d) :
    ∃ p : ℝ → Vec d, Continuous p ∧ (2:ℝ) • p 0 = extendC G.bracketQ x y ∧
      ∀ t : ℝ, G.logMul (t • x) (t • y) - t • (x+y) = t^2 • p t := by
  choose p h h0 he using G.bracketQ_spec x y
  exact ⟨fun t i => p i t,continuous_pi h,funext h0,fun t => funext fun i => he i t⟩

theorem map_extendC (f : Vec d →ₗ[ℝ] Vec e)
    (hf : ∀ x y, f (G.logMul x y) = H.logMul (f x) (f y)) (x y : Vec d) :
    f (extendC G.bracketQ x y) = extendC H.bracketQ (f x) (f y) := by
  obtain ⟨p,hp,hp0,hp'⟩ := G.bracket_ray x y
  obtain ⟨q,hq,hq0,hq'⟩ := H.bracket_ray (f x) (f y)
  rw [← hp0,← hq0,map_smul]
  congr 1
  have he (t : ℝ) (ht : t ≠ 0) : f (p t) = q t := by
    apply (smul_right_inj (pow_ne_zero 2 ht)).mp
    rw [← map_smul,← hp',← hq',map_sub,hf,map_smul,map_smul,map_smul,map_add]
  funext i
  exact BCH.continuous_zero
    (continuous_apply i |>.comp (f.continuous_of_finiteDimensional.comp hp))
    (continuous_apply i |>.comp hq) (fun t ht => congrFun (he t ht) i)

theorem map_bracketQ (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, extendQ f (G.logMul x y) = H.logMul (extendQ f x) (extendQ f y))
    (x y : VecQ d) : f (G.bracketQ x y) = H.bracketQ (f x) (f y) := by
  apply BCH.rat_injective
  rw [← extendQ_apply,← extendC_apply,map_extendC _ hf,extendQ_apply,extendQ_apply,extendC_apply]

theorem Hom.logQ_bracket (π : G.Hom H) (hc : Continuous π.toFun) (x y : VecQ d) :
    π.logQ hc (G.bracketQ x y) = H.bracketQ (π.logQ hc x) (π.logQ hc y) :=
  map_bracketQ _ (π.logQ_logMul hc) x y

#print axioms map_bracketQ
#print axioms Hom.logQ_bracket
end Cyclic.Orders.Nil.Model
end
