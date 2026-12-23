import OrdersRecloseCover

/-! Every linear combination of a fixed list
with the integral coordinates of a probe has a bounded
column representative. The test is evaluated on the
original grid basis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)
variable {d m p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (ω : Fin m → Vec d)
    {l : Vec (d+m) →ₗ[ℝ] ℝ} {ρ : ℝ}
variable {I Y : Type} [Fact (Nat.Prime p)] [AddCommGroup Y] [Module (ZMod p) Y]
    [FiniteDimensional (ZMod p) Y] {b : ℕ}
    (f : (Vec d →ₗ[ℝ] ℝ) → Y) (L : I → Y →ₗ[ZMod p] ZMod p)


def residueMap (g : Fin d → Y) (k : Vec d →ₗ[ℝ] ℝ) :=
  ∑ j, ⌊k (axis j)⌋ • g j

def turns : ℝ →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x => (x:UnitAddCircle)) (fun _ _ => AddCircle.coe_add ..)

lemma axis_integral (j : Fin d) : integral (axis j) := by
  intro i
  refine ⟨if i=j then 1 else 0,?_⟩
  simp [axis,Pi.single_apply]

lemma basis_action {k : Vec d →ₗ[ℝ] ℝ}
    (hk : ∀ x, integral x → ∃ a : ℤ, k x = a) (v : Vec d) :
    k v = ∑ j, ⌊k (axis j)⌋ • v j := by
  conv_lhs => rw [← expansion v,map_sum]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨z,hz⟩ := hk _ (axis_integral j)
  rw [map_smul,smul_eq_mul,hz,Int.floor_intCast,zsmul_eq_mul,mul_comm]

omit [FiniteDimensional (ZMod p) Y] in
theorem realized (g : Fin d → Y) : Realizable (residueMap g) L := by
  intro h
  let a := fun j => h.2 * L h.1 (g j)
  let w := fun j => center (a j)
  refine ⟨w,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,?_⟩
  · intro j
    rw [Real.norm_eq_abs]
    exact (center_bound _).trans (by norm_num)
  intro k hk
  rw [basis_action hk w]
  change _ = turns (∑ j, ⌊k (axis j)⌋ • w j)
  simp only [residueMap,map_sum,map_zsmul,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show turns (w j) = ZMod.toAddCircle (a j) from center_circle _,← map_zsmul (ZMod.toAddCircle : ZMod p →+ UnitAddCircle)]
  congr 1
  unfold a
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_left_comm]

#print axioms axis_integral
#print axioms basis_action
#print axioms realized

end Cyclic.Orders.Joint.Reclose
end
