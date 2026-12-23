import OrdersTensorWeights

/-! In the old rows replace the entire hidden
input by its ordinary real residue. In the new rows replace
only the integer retraction. The difference in each new
pair direction belongs to the selected space. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Retraction Tube shear turns)
open NearFour.Exact.KernelGrid (cast cast_surj)
open Refine (shadow)
variable {S} (P : ∀ i, Submodule ℝ (Vec (S.newWidth i))) (R : ∀ i, Retraction (P i))


def Opposite.repaired (A : Opposite p r) {W : Submodule ℝ (Vec r)} (J : Retraction W)
    (u : ZMod p × ZMod p) :=
  J.P (A.base u.1 u.2) + (A.H u - J.P (A.H u))

lemma Opposite.Valid.repair {A : Opposite p r} {W : Submodule ℝ (Vec r)}
    {i : Fin 3} (h : A.Valid n D i) (J : Retraction W)
    {u : ZMod p × ZMod p} (hu : shadow D i u.1 u.2) :
    Coord.integral (A.H u - A.repaired J u) ∧ A.H u - A.repaired J u ∈ W := by
  have he : A.H u - A.repaired J u = J.P (A.H u - A.base u.1 u.2) := by
    rw [Opposite.repaired,map_sub]
    abel
  rw [he]
  exact J.image _ (h.residue hu)

variable (S) in
def Sheet.repaired (x : Point (ZMod p)) : Vec S.width :=
  S.stack (fun i j => S.coarseSlot (entry i x) j •
    (S.old i).base (companion i x).1 (companion i x).2)
    (fun i j => S.X (entry i x) j • (S.slope i).lower.repaired (R i) (companion i x))

lemma present_pair {x : Point (ZMod p)} (hx : D x) (i : Fin 3) :
    shadow D i (companion i x).1 (companion i x).2 :=
  ⟨entry i x,by rwa [TripleSlope.again]⟩

lemma int_product {x : ℝ} {v : Vec r} (hx : ∃ z : ℤ, x = z) (hv : integral v) :
    integral (x • v) := by
  obtain ⟨z,rfl⟩ := hx
  intro i
  obtain ⟨t,ht⟩ := hv i
  exact ⟨z*t,by rw [Pi.smul_apply,smul_eq_mul,ht,Int.cast_mul]⟩

#print axioms Opposite.Valid.repair
#print axioms present_pair
#print axioms int_product

end Cyclic.Orders.Joint.Response
end
