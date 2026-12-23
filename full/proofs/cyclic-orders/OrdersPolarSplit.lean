import OrdersPolarArray

/-! At every displacement split the actual first
row into a linear reading of the ordinary part and one of
the expanded mixed array. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
open NearFour.Exact.KernelGrid (cast)
variable (W : Submodule ℝ (Point (ZMod p) → ℝ))
open Reclose (insertTop shear model)
open NearFour.Exact.Periods (dot dot_apply)


omit [Fact (Nat.Prime p)] [Tall.Scale] in
lemma inside_dual (b v : Vec m) (x : Vec (m+1)) :
    inside b v x = dot (fun i => mainRow b i x) v := by
  rw [inside_apply,dot_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma opening_split (x : Vec (G.S.q+G.S.width+G.m+1)) :
    ∃ (P : Y G.S.q →ₗ[ℝ] ℝ) (Q : Vec G.S.width →ₗ[ℝ] ℝ), ∀ z,
      G.S.openedAt G.H G.b z x = P (G.S.pure z) + Q (G.S.expanded G.H z) := by
  let M := (dot (fun i => mainRow G.b i x)).comp (insertTop G.m)
  let P := (G.S.ratio * x 0) • (LinearMap.fst ℝ ℝ (Vec G.S.q)) -
    (M.comp (insertTop G.S.width)).comp (LinearMap.snd ℝ ℝ (Vec G.S.q))
  let Q := M.comp (shear G.S.mixedTop)
  refine ⟨P,Q,fun z => ?_⟩
  change (G.S.ratio * (G.S.pure z).1)*x 0 + inside G.b
    (insertTop G.m (model G.S.mixedTop (G.S.bare z) (G.S.expanded G.H z))) x = _
  rw [inside_dual]
  change _ + M (model G.S.mixedTop (G.S.bare z) (G.S.expanded G.H z)) =
    ((G.S.ratio*x 0)*(G.S.pure z).1 - M (insertTop G.S.width (G.S.pure z).2)) +
    M (shear G.S.mixedTop (G.S.expanded G.H z))
  rw [model,map_add,Sheet.bare,map_neg,map_neg]
  ring

variable {G Z W}

theorem Contains.actual (hw : Contains G Z W) (hz : extendsAll G Z)
    (x : Vec (G.S.q+G.S.width+G.m+1)) :
    (fun z => G.S.openedAt G.H G.b z x) ∈ W := by
  obtain ⟨P,Q,h⟩ := opening_split G x
  simp only [h]
  exact W.add_mem (hw.visible (pure_plain G Z hz P)) (hw.read hz Q)

#print axioms inside_dual
#print axioms opening_split
#print axioms Contains.actual

end Cyclic.Orders.Joint.Polarize
end
