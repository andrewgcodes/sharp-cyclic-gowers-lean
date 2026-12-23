import OrdersPolarAverage

/-! Apply the triaffine calculation to a visible
singleton times a biaffine form on its two partners. The
coefficient may also have a constant part. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open NearFour (Freiman)
open NearFour.Exact (Extends Tri)
open NearFour.Exact.Axis (pull eval_pull)
open Response (MeasuredGraph toSteps)
variable {d : ℕ}


variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t)

set_option maxHeartbeats 1900000 in
theorem ordinary_product (i j k : Fin 3) (a : ℝ) (M : Vec m →ₗ[ℝ] ℝ) (Q : BiAffine l s)
    {U : ZMod p → Vec m} {X : ZMod p → Vec l} {Y : ZMod p → Vec s}
    {Z : ZMod p → Vec d}
    (hu : Freiman (usedAt (G.D ∘ (toSteps p).symm) i) U)
    (hx : Freiman (usedAt (G.D ∘ (toSteps p).symm) j) X)
    (hy : Freiman (usedAt (G.D ∘ (toSteps p).symm) k) Y)
    (eu : Extends (rescale G U i) Z) (ex : Extends (rescale G X j) Z)
    (ey : Extends (rescale G Y k) Z) :
    ∃ T : Tri d, ∀ h, G.T h →
      ∑ b, alternating (fun w => (a + M (U (pointOn G h b w i))) *
        Q.eval (X (pointOn G h b w j)) (Y (pointOn G h b w k))) = average (Z ∘ h) T := by
  obtain ⟨T,hT⟩ := average_lift M Q eu ex ey
  refine ⟨T,fun h hh => ?_⟩
  let v := fun z => M (step G.u G.v (commonSlope 3) i U (h z))
  let u := fun z => step G.u G.v (commonSlope 3) j X (h z)
  let w := fun z => step G.u G.v (commonSlope 3) k Y (h z)
  let c := fun b => a + M (U (G.u i + G.v b))
  let x := fun b => X (G.u j + G.v b)
  let y := fun b => Y (G.u k + G.v b)
  have hslot (b W) : a + M (U (pointOn G h b W i)) = affineSlot (c b) v W := by
    rw [pointOn,vertex_law hu (G.mask h hh),map_add,map_sum,← add_assoc]
    rfl
  have hx' (b W) : X (pointOn G h b W j) = aff (x b) u W :=
    vertex_law hx (G.mask h hh) b W
  have hy' (b W) : Y (pointOn G h b W k) = aff (y b) w W :=
    vertex_law hy (G.mask h hh) b W
  simp only [hslot,hx',hy']
  rw [triaffine_sum,hT]
  simp only [rescale,map_smul,smul_eq_mul,Function.comp_def,v,u,w]

#print axioms ordinary_product

end Cyclic.Orders.Joint.Polarize
end
