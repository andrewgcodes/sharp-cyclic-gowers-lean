import OrdersDecodeTable
import OrdersActivationTensor

/-! Return to the original vector outputs and original
measurement columns. The coarse scalar is evaluated by the
additive retraction after the real forms have been combined. -/
noncomputable section
namespace Cyclic.Orders.Joint.Decode
open Finset
open NearFour (Vec Lifts BiAffine)
open NearFour.Slope (Y read Gap)
open NearFour.Metric (Close)
open Drift (Space step real project)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p m n b c r s : ℕ} {U : Vec d} {W : Submodule ℝ (Vec d)} {R B : ℝ}
open Cyclic.Orders.Joint.Scale (Term Decomposition)
open Activation (Retraction)
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {z v h j a : ℕ} {x u : ZMod p → Coeff r} {P : ZMod p × ZMod p → Prop}
    {f : ZMod p → ZMod p → V} {D : ℕ} {Q : Fin d → V}
    (A : Retraction f Q)
    [NeZero p] (T : Decomposition (step A.coeff W) (project A.coeff W) x u P
      (fun s t => real A.coeff W (D • A.scalar s t)) v b c h z)

theorem vector (L : Vec r →ₗ[ℝ] Vec r)
    (X : ZMod p → Vec r) (hX : Lifts n X) (hx : ∀ s i, (x s i:ℝ) = L (X s) i)
    (hW : Gap A.coeff W R) (hR : 2^z + d*R + 1 ≤ 2^j)
    (hb : b+n ≤ a) (hc : c+n ≤ a) (hj : j ≤ a) :
    ∃ (r' s' : ℕ) (g : Coeff r → Coeff r → V),
    ∃ M : Menu.Plane p r' s' d a T.E
      (fun s t => (T.D*D) • f s t - g (u s) (u t)), M.U = Q := by
  obtain ⟨r',s',X',Y',P',Q',g,hZ,hY,H⟩ := scalar T L X hX hx hW hR
  choose! e he hi hh using H
  refine ⟨r',s',fun s t => A.restore (g s t),
    ⟨X',Y',Q,Response.restored A.restore A.coeff P' Q',Q',e,hZ.mono hb,hY.mono hc,?_,hi,?_⟩,rfl⟩
  · intro s t h i
    exact (he _ _ h i).trans (pow_le_pow_right₀ (by norm_num) hj)
  intro s t h
  have H₁ := A.decode hZ hY P' Q' s t (e s t) (T.D*D) (g (u s) (u t)) (hi _ _ h)
    (by rw [mul_smul];exact hh _ _ h)
  exact sub_eq_iff_eq_add.mpr H₁

#print axioms vector
end Cyclic.Orders.Joint.Decode
end
