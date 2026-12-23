import OrdersDenomQuantRetract
import OrdersCoordQuantDefs

/-! The retraction for the binomial model is a coordinate selection
after applying the triangular chart. Thus only the chart and the
forward homomorphism enter its quantitative inverse bound. -/

noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Tri.Quant
open scoped Classical
set_option autoImplicit false
variable {d k a c : ℕ} {G : Model d} {M B : ℝ}

theorem UnitBound.left_lip (h : UnitBound G B) :
    BoxLip B G.step (representation G).left := by
  refine ⟨(representation G).retraction.zero,fun R hR x y hx hy => ?_⟩
  let σ := (representation G).has_keys.choose
  have hp := zero_le_one.trans h.one
  have hR₀ := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (norm_le_pi_norm ((unitRaw G).encode x - (unitRaw G).encode y)
    (σ i)).trans (h.encode R hR x y hx hy)

def inverse_exp (k a c : ℕ) := cost (max k (max a c))

theorem inverse_of_bounds (G : Model d) (hk : G.step = k) (hM : 1 ≤ M)
    (hU : UnitBound G ((2*((d:ℝ)+1))^a))
    (hπ : ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖(representation G).hom.toFun x - (representation G).hom.toFun y‖ ≤
        (2*((d:ℝ)+1)*M*R)^c * ‖x-y‖)
    (x y : Vec d) (b : Vec (Tri.dim (grade G)))
    (hb : ‖b‖ ≤ ((2*((d:ℝ)+1)*M)^inverse_exp k a c)⁻¹)
    (he : (representation G).model.EquivMod
      ((representation G).model.mul b ((representation G).hom.toFun x))
      ((representation G).hom.toFun y)) :
    G.dist x y ≤ (2*((d:ℝ)+1)*M)^inverse_exp k a c * ‖b‖ := by
  let u := max k (max a c)
  let P := 2*((d:ℝ)+1)
  let D := P*M
  have hp : 2 ≤ P := by unfold P; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hd : P ≤ D := le_mul_of_one_le_right (by linarith) hM
  have hd₁ : 1 ≤ D := by linarith
  have hd₂ : 2 ≤ D := hp.trans hd
  have hu : G.step ≤ u := hk.le.trans (le_max_left _ _)
  have hu' : (representation G).model.step ≤ u := hu
  have hu₁ : a ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hu₂ : c ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hle : P^a ≤ D^u :=
    (pow_le_pow_left₀ (by linarith) hd _).trans (pow_le_pow_right₀ hd₁ hu₁)
  have hf : BoxLip (D^c) c (representation G).hom.toFun := by
    refine ⟨(representation G).hom.zero,fun R hR x y hx hy => ?_⟩
    have hm : D^c * R^c = (2*((d:ℝ)+1)*M*R)^c := (mul_pow D R c).symm
    rw [hm]
    exact hπ R hR x y hx hy
  exact Tri.Quant.inverse_bound hd₂ (hU.chart.mono hle) hu'
    (hf.mono (pow_le_pow_right₀ hd₁ hu₂) hu₂ (pow_nonneg (by linarith) _))
    (hU.left_lip.mono hle hu (zero_le_one.trans hU.one))
    (representation G).retraction hb he

#print axioms UnitBound.left_lip
#print axioms inverse_of_bounds
end Cyclic.Orders.Nil.Bin
end
