import OrdersPromoteDefs
import OrdersCoordAdjointQ
import OrdersNetworkPair
import OrdersShortRationalDensity
import OrdersLayersLie
import OrdersBracketCost

/-! The displacement in the paired cube need not be rational. Rational
approximations are applied only to a closed linear subspace. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d e j B : ℕ} {G : Model d} {J : Model e}

theorem Model.faceSpace_natural (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, extendQ f (G.logMul x y) = J.logMul (extendQ f x) (extendQ f y))
    (hl : ∀ i, G.layerQ i ≤ (J.layerQ i).comap f) (j B : ℕ) :
    G.faceSpace j B ≤ (J.faceSpace j B).comap f := by
  intro x hx
  rw [Submodule.mem_comap,J.mem_faceSpace]
  rw [G.mem_faceSpace] at hx
  refine ⟨hl _ hx.1,fun b hb hc => hx.2 (b.comp f) ?_ (hc.pull f (map_bracketQ f hf))⟩
  exact fun _ hu => hb (hl _ hu)

theorem Model.faceSpace_le_joint {W : Submodule ℚ (VecQ d)} (h : G.JointCost W B)
    (hW : G.layerQ j ≤ W) : G.faceSpace j B ≤ W := by
  intro x hx
  by_contra hn
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_ne_zero ℚ
    (show W.mkQ x ≠ 0 from fun e => hn ((Submodule.Quotient.mk_eq_zero W).mp e))
  have hk : W ≤ (b.comp W.mkQ).ker := by
    rw [LinearMap.ker_comp]
    intro y hy
    rw [Submodule.mem_comap,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hy]
    exact Submodule.zero_mem _
  exact hb (((G.mem_faceSpace j B x).mp hx).2 _ (hW.trans hk) (h.scalar hk))

namespace Pair
variable (G)

def twistPair (t x : Vec d) := pack G x (G.mul (G.mul t x) (G.inv t))

lemma twist_agree (t x : Vec d) {n : ℕ} (hx : G.level n x) :
    G.Agree (n+1) x (G.mul (G.mul t x) (G.inv t)) := by
  have h : G.Agree (n+1) (G.mul x t) (G.mul t x) := by
    intro i hi
    rw [G.mul_low hx (G.level_one t) i hi,G.mul_low (G.level_one t) hx i (by omega),add_comm]
  simpa only [G.mul_inv_cancel_right] using G.mul_agree h
    (show G.Agree (n+1) (G.inv t) (G.inv t) from fun _ _ => rfl)

@[simp] lemma twist_left (t x : Vec d) : (left G).toFun (twistPair G t x) = x :=
  pack_left _ _ _

lemma twist_right (t x : Vec d) : (right G).toFun (twistPair G t x) =
    G.mul (G.mul t x) (G.inv t) := pack_right G (twist_agree G _ _ (G.level_one _))

lemma twist_level (t : Vec d) {n : ℕ} {x : Vec d} (hx : G.level n x) :
    (H G).level n (twistPair G t x) := by
  rw [level_iff,twist_left,twist_right]
  exact ⟨hx,twist_agree G _ _ hx⟩

lemma twist_mul (t x y : Vec d) : twistPair G t (G.mul x y) =
    (H G).mul (twistPair G t x) (twistPair G t y) := by
  apply joint_injective G
  · simp only [Model.Hom.mul,twist_left]
  simp only [Model.Hom.mul,twist_right,G.assoc,G.inv_mul_cancel]

lemma twist_cont : Continuous (Function.uncurry (twistPair G)) :=
  (pack_continuous G).comp (continuous_snd.prodMk (G.continuous_mul.comp
    (G.continuous_mul.prodMk (G.continuous_inv.comp continuous_fst))))

def twistQ (u : VecQ d) : VecQ d →ₗ[ℚ] VecQ (dim G) :=
  (joinQ G).comp (LinearMap.id.prod (G.adjDiffQ u + LinearMap.id))

lemma twist_log (u : VecQ d) (x : Vec d) :
    extendQ (twistQ G u) (G.log x) = (H G).log (twistPair G (G.exp (realQ u)) x) := by
  let t := G.exp (realQ u)
  obtain ⟨A,hA⟩ := G.linearize_mul (J := H G) (φ := twistPair G t)
    ((twist_cont G).comp (continuous_const.prodMk continuous_id)) (twist_mul G t)
  have he : extendQ (twistQ G u) = A := by
    apply of_rational_eq
    intro y
    rw [extendQ_apply,hA,twistPair,pack_log G (twist_agree G _ _ (G.level_one _)),G.log_exp]
    have hr : realQ (G.adjDiffQ u y + y) =
        G.log (G.mul (G.mul t (G.exp (realQ y))) (G.inv t)) := by
      rw [realQ_add,← extendQ_apply,G.extend_adjDiffQ,G.adjDiff_apply,sub_add_cancel]
    rw [← hr]
    change realQ (rawPack G y (G.adjDiffQ u y + y)) = _
    funext i
    revert i
    apply keys <;> intro i <;> simp [Sharp.Vertical.realQ]
  rw [he,hA,G.exp_log]

lemma twist_face (t : Vec d) {x : Vec d} (hx : G.log x ∈ realSpace (G.faceSpace j B)) :
    (H G).log (twistPair G t x) ∈ realSpace ((H G).faceSpace j B) := by
  let f := fun y => (H G).log (twistPair G (G.exp y) x)
  have hf : Continuous f := (H G).smooth_log.continuous.comp
    ((twist_cont G).comp (G.smooth_exp.continuous.prodMk continuous_const))
  rw [← G.exp_log t]
  apply Promotion.on_realSpace (realSpace ((H G).faceSpace j B)).closed_of_finiteDimensional
    hf _ (show G.log t ∈ realSpace (⊤ : Submodule ℚ (VecQ d)) by rw [realSpace_top]; trivial)
  intro u _
  have hm (y z : Vec d) :
      extendQ (twistQ G u) (G.logMul y z) =
        (H G).logMul (extendQ (twistQ G u) y) (extendQ (twistQ G u) z) := by
    simp only [Model.logMul,twist_log,twist_mul]
    have he (w : Vec d) := twist_log G u (G.exp w)
    simp only [G.log_exp] at he
    rw [he,he,Model.exp_log,Model.exp_log]
  have hl (i : ℕ) : G.layerQ i ≤ ((H G).layerQ i).comap (twistQ G u) := by
    intro z hz
    have ht := twist_log G u (G.exp (realQ z))
    rw [G.log_exp,extendQ_apply] at ht
    rw [Submodule.mem_comap,← realQ_mem_realSpace_iff,ht,Model.log_mem_layerQ]
    exact twist_level G _ ((G.exp_level _ _).mpr ((G.mem_layerQ _ _).mp (realSpace_mem hz)))
  have h := realSpace_mono (Model.faceSpace_natural _ hm hl j B) hx
  rw [realSpace_comap,Submodule.mem_comap,twist_log] at h
  exact h

#print axioms Model.faceSpace_le_joint
#print axioms twist_face
end Pair
end Cyclic.Orders.Nil
end
