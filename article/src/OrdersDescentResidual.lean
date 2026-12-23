import OrdersHaarPull
import OrdersDenomFrameDefs
import OrdersDescentEdgeDefs

/-! Cancellation on the top layer and against larger invariant factors.
Halving the paired residual makes a continuous unit test for induction. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar coeff_integral)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t : ℕ} {G : Model d}

namespace Central
variable (A : Central G t) (F : G.Readout)

theorem mode_top (hp : G.TopPure F) (χ : Z t) : G.TopPure (A.mode F χ) := by
  intro x hx
  obtain ⟨c,hc,he⟩ := hp x hx
  refine ⟨c,hc,fun y => ?_⟩
  simp only [mode_apply,coeff_integral,A.commute,he,mul_left_comm _ c,integral_const_mul]

theorem pair_top (hp : G.TopPure F) (n₀ n₁ : Torus t) (v z : Vec d)
    (hz : G.level G.step z) (x : G.Space) :
    A.edgePair F n₀ n₁ v (G.leftAction z x) = A.edgePair F n₀ n₁ v x := by
  obtain ⟨c, hc, he⟩ := hp z hz
  have hcomm : G.mul v z = G.mul z v := by
    have h : G.mul (G.topPart z) v = G.mul v (G.topPart z) := G.topLift.commute z v
    rwa [G.topPart_fixed hz,eq_comm] at h
  have hm : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]; norm_num
  rw [edgePair,edgePair,← G.action_mul, hcomm,G.action_mul, A.commute n₀,
    A.commute n₁,he,he,map_mul,mul_mul_mul_comm,hm,one_mul]

theorem residual_top (hp : G.TopPure F) (n₀ n₁ : Torus t) (v z : Vec d)
    (hz : G.level G.step z) (x : G.Space) :
    A.edgeResidual F n₀ n₁ v (G.leftAction z x) = A.edgeResidual F n₀ n₁ v x := by
  simp only [edgeResidual,edgeProjected,A.commute _ z, A.pair_top F hp n₀ n₁ v z hz]

def halfResidual (n₀ n₁ : Torus t) (v : Vec d) : G.Readout :=
  ⟨fun x => A.edgeResidual F n₀ n₁ v x / 2, (A.residual_cont F n₀ n₁ v).div_const _⟩

theorem halfResidual_apply (n₀ n₁ : Torus t) (v : Vec d) (x : G.Space) :
    A.halfResidual F n₀ n₁ v x = A.edgeResidual F n₀ n₁ v x / 2 := rfl

theorem half_top (hp : G.TopPure F) (n₀ n₁ : Torus t) (v z : Vec d)
    (hz : G.level G.step z) (x : G.Space) :
    A.halfResidual F n₀ n₁ v (G.leftAction z x) = A.halfResidual F n₀ n₁ v x := by
  rw [halfResidual_apply,halfResidual_apply,A.residual_top F hp _ _ _ z hz]

theorem half_bound (hf : ∀ x, ‖F x‖ ≤ 1) (n₀ n₁ : Torus t) (v : Vec d) (x : G.Space) :
    ‖A.halfResidual F n₀ n₁ v x‖ ≤ 1 := by
  rw [halfResidual_apply,norm_div,Complex.norm_ofNat,div_le_one (by norm_num)]
  exact A.residual_bound F hf n₀ n₁ v x

theorem residual_scale (n₀ n₁ : Torus t) (v : Vec d) (k : ℕ) :
    ‖G.meanCube k (A.edgeResidual F n₀ n₁ v)‖ =
      (2:ℝ)^(2^k:ℕ) * ‖G.meanCube k (A.halfResidual F n₀ n₁ v)‖ := by
  have hs (x : G.Space) : A.edgeResidual F n₀ n₁ v x = (2:ℂ) * A.halfResidual F n₀ n₁ v x := by
    rw [halfResidual_apply]; ring
  have ht (r : ℕ) : Gowers.twist r (2 : ℂ) = 2 := by simp [Gowers.twist,map_ofNat]
  have hp : G.meanCube k (A.edgeResidual F n₀ n₁ v) =
      (2:ℂ)^(2^k:ℕ) * G.meanCube k (A.halfResidual F n₀ n₁ v) := by
    simp only [Model.meanCube,Model.mixed,Model.productAt,hs,Gowers.twist_mul,ht,
      prod_mul_distrib,prod_const,card_univ,Coord.Vertex,Fintype.card_finset,
      Fintype.card_fin,integral_const_mul]
  rw [hp,norm_mul,norm_pow,Complex.norm_ofNat]

theorem mode_zero_fixed (g : G.Readout) (hg : ∀ z x, g (A.act z x) = g x) :
    A.mode g 0 = g := by
  apply ContinuousMap.ext
  intro x
  simp [mode_apply,coeff_integral,hg,mFourier_zero]

theorem residual_orthogonal (n₀ n₁ : Torus t) (v : Vec d) (g : G.Readout)
    (hg : ∀ z x, g (A.act z x) = g x) :
    G.pairing (A.edgeResidual F n₀ n₁ v) g = 0 := by
  let P : G.Readout := ⟨_,A.pair_cont F n₀ n₁ v⟩
  have he (x) : A.edgeProjected F n₀ n₁ v x = A.mode P 0 x := by
    simp [edgeProjected,mode_apply,P,coeff_integral,mFourier_zero]
  have hi (B : G.Readout) : Integrable (fun x => B x * conj (g x)) G.haar :=
    (B.continuous.mul (Complex.continuous_conj.comp g.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ht := A.mode_pairing P g 0
  rw [A.mode_zero_fixed g hg] at ht
  change (∫ x, A.edgeResidual F n₀ n₁ v x * conj (g x) ∂G.haar) = 0
  simp only [edgeResidual,he,sub_mul]
  change (∫ x, P x * conj (g x) - A.mode P 0 x * conj (g x) ∂G.haar) = 0
  rw [integral_sub (hi P) (hi (A.mode P 0)), sub_eq_zero]
  exact ht.symm

end Central

namespace Frame
variable {N W : Submodule ℚ (VecQ d)} (A : Frame G N t) (F : G.Readout)

theorem residual_cancel (n₀ n₁ : Torus t) (v : Vec d) (hW : N ≤ W) (g : G.Readout)
    (hg : G.invariantBy W g) : G.pairing (A.action.edgeResidual F n₀ n₁ v) g = 0 := by
  apply A.action.residual_orthogonal
  intro z x
  obtain ⟨y,hy,he⟩ := A.act_left z
  rw [he]
  exact hg y (Sharp.Vertical.realSpace_mono hW hy) x

theorem half_cancel (n₀ n₁ : Torus t) (v : Vec d) (hW : N ≤ W) (g : G.Readout)
    (hg : G.invariantBy W g) : G.pairing (A.action.halfResidual F n₀ n₁ v) g = 0 := by
  have he := A.residual_cancel F n₀ n₁ v hW g hg
  unfold Model.pairing at he ⊢
  simp only [Central.halfResidual_apply,div_mul_eq_mul_div,integral_div,he,zero_div]

#print axioms Central.residual_top
#print axioms Central.half_top
#print axioms Central.residual_scale
#print axioms residual_cancel
#print axioms half_cancel
end Frame
end Cyclic.Orders.Nil
end
