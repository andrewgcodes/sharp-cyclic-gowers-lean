import OrdersDecodeVector
import OrdersScaleLinked

/-! The true C1 identity on an arbitrary compared pair set,
including its fixed list of generators and coarse term. -/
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
open Activation (Retraction)
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError)
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {z v h j a w C : ℕ} {P : ZMod p × ZMod p → Prop}
    {f : ZMod p → ZMod p → V} {D : ℕ} {Q : Fin d → V}
    (A : Retraction f Q) {X : ZMod p → Vec r}
    [NeZero p] (T : Chart.Data n (Chart.Data.laterBase w) C X)

def measured (A : Retraction f Q) (W : Submodule ℝ (Vec d)) (D : ℕ)
    (s t : ZMod p) := real A.coeff W (D • A.scalar s t)

set_option maxHeartbeats 2700000 in
theorem decode
    (hb : Scale.Budget p r d n C m (paired v n w) (94*w) (pairCost w) (pairError w m) b c h z R)
    (hX : Lifts n X) (hs : NearFour.StableGrid n X)
    (hf : NearFour.Separate P (measured A W D))
    (hW : Gap A.coeff W R) (hR : 2^z + d*R + 1 ≤ 2^j)
    (he : Chart.Data.Compared (step A.coeff W) m v w (measured A W D) X T P)
    (h₁ : b+n ≤ a) (h₂ : c+n ≤ a) (h₃ : j ≤ a) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 2^h ∧
    ∃ S : ZMod p × ZMod p → Prop, (∀ z, S z → P z) ∧
      eps (density (paired v n w) b c) ≤ Cube.pr S ∧
    ∃ (r' s' : ℕ) (g : Coeff r → Coeff r → V),
    ∃ M : Menu.Plane p r' s' d a S
      (fun s t => (l*D) • f s t - g (T.coarse s) (T.coarse t)), M.U = Q := by
  obtain ⟨hl⟩ := Rectify.from_gap hW
  have hu : Function.Surjective (project A.coeff W) := QuotientAddGroup.mk'_surjective _
  obtain ⟨M⟩ := Scale.linked T _ hu hb hX hs hf hl he
  refine ⟨M.D,M.pos,M.bound,M.E,M.sub,M.mass,?_⟩
  exact vector (D:=D) A M (NearFour.ShortGrid.mask T.axis C T.dual) X hX T.parts.readout
    hW hR h₁ h₂ h₃

#print axioms decode
end Cyclic.Orders.Joint.Decode
end
