import OrdersNetworkLiftCompress

/-! Enforce associativity integrally before averaging. No residual
error term is averaged. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}
namespace LinearLift
variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

open scoped Matrix

def cost (n : ℕ) :=
  radius n + colBits n * (4*radius n) + (tagBits n+tagBits n+tagBits n)

variable [Fintype H]

theorem project (hs : Stable B) (g : H → V) (P : Fin d → V)
    (w : H → H → Fin d → ℤ) (hm : 2 ≤ m) (hd : d ≤ m)
    (hP : ∀ i, Uses n D (P i)) (hw : ∀ x y i, (w x y i).natAbs ≤ 1)
    (he : ∀ x y, B.near t (defect g x y - ∑ i, w x y i • P i)) :
    ∃ (A : Fin d → V) (z : H → Fin d → ℚ),
      (∀ i, Uses (n+m^5) D (A i)) ∧ (∀ x i, |z x i| ≤ (2:ℚ)^(m^6)) ∧
      (∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) ∧
      ∀ x y, B.near (t+d*(4*t)) (defect g x y -
        Fintype.linearCombination ℚ A (defect z x y)) := by
  obtain ⟨piv⟩ := exists_pivot (discrepancy w) (discrepancy_le w hw)
  let u := fun x y => piv.proj *ᵥ w x y
  have hu : ∀ x y i, (u x y i).natAbs ≤ 2^(m^6) :=
    fun x y i => (piv.proj_vec_le _ (hw x y) i).trans (proj_coeff_bound hm hd)
  have hc : ∀ x y, defect (primitive u) x y = rat (u x y) :=
    fun x y => funext (primitive_defect u (projected_cocycle w piv) x y)
  have hb : piv.D ≤ 2^(m^5) := piv.D_le.trans (height_le_bound.trans (bound_le hm hd
    (show 2^2 ≤ 2^m from Nat.pow_le_pow_right (by decide) hm)))
  refine ⟨fun i => (piv.D:ℚ)⁻¹ • P i,primitive u,fun i => (hP i).div piv.D_pos hb,?_,?_,?_⟩
  · intro x i
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using primitive_le u hu x i
  · exact fun x y i => ⟨u x y i,congrFun (hc x y) i⟩
  · intro x y
    rw [hc,Individual.evaluate_int]
    simpa only [one_smul,u] using
      project_error B hs g 1 P w piv (t:=t) (by simpa only [one_smul]) x y

lemma merge (g T : H → V) (hc : Correct B D n (n^50) f g T) (hd : d ≤ colBits n)
    (A : Fin d → V) (z : H → Fin d → ℚ)
    (he : ∀ x y, B.near (radius n+d*(4*radius n)) (defect g x y -
      Fintype.linearCombination ℚ A (defect z x y))) :
    ∃ W : H → V, (∀ x, f x = W x + Fintype.linearCombination ℚ A (z x) + T x) ∧
      ∀ x y, B.near (cost n) (defect W x y) := by
  let L := Fintype.linearCombination ℚ A
  let W := fun x => f x - T x - L (z x)
  refine ⟨W,fun x => by unfold W L;abel,?_⟩
  intro x y
  have h := B.triangle (he x y) (B.minus (B.triangle (hc.2.2 x) (hc.2.2 y)) (hc.2.2 (x+y)))
  apply B.mono (show radius n+d*(4*radius n)+(tagBits n+tagBits n+tagBits n) ≤ cost n from
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _) _)
  have ha : defect W x y = defect g x y - L (defect z x y) +
      ((f x - g x - T x) + (f y - g y - T y) - (f (x+y) - g (x+y) - T (x+y))) := by
    simp only [W,defect,map_sub,map_add]
    abel
  rw [ha]
  exact h

#print axioms project
#print axioms merge
end LinearLift
end Cyclic.Orders.Agreement
end
