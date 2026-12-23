import OrdersRecloseAngle
import ShortRank

/-! A bounded integer family determines a single
minor. Once the prime exceeds its size, every character
annihilating that family also vanishes on every integral
point of its real span. The tested point has no size bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Matrix
open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
variable {d n p : ℕ} {I : Type} {a : I → Fin d → ℤ}


def rowSpace (a : I → Fin d → ℤ) :=
  Submodule.span ℝ (Set.range fun i => cast d (a i))

lemma projected_zero (P : Short.Pivot a (2^n)) (z : Fin d → ℤ)
    (hz : cast d z ∈ rowSpace a) : P.proj *ᵥ z = 0 := by
  let T := (P.proj.map fun x => (x:ℝ)).mulVecLin
  have he (w : Fin d → ℤ) : T (cast d w) = cast d (P.proj *ᵥ w) := by
    funext i
    change (P.proj.map (fun x => (x:ℝ)) *ᵥ (fun j => (w j:ℝ))) i = ((P.proj *ᵥ w) i : ℝ)
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Int.cast_sum,Int.cast_mul]
  have hk : rowSpace a ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [he,P.proj_kills,map_zero])
  have h₀ := LinearMap.mem_ker.mp (hk hz)
  rw [he] at h₀
  funext i
  apply Int.cast_injective (α:=ℝ)
  rw [Pi.zero_apply,Int.cast_zero]
  exact congrFun h₀ i

theorem row_saturation [hp : Fact (Nat.Prime p)] (hn : 2 ≤ n) (hd : d ≤ n)
    (hl : 2^(n^5) < p) (ha : ∀ i j, (a i j).natAbs ≤ 2^n)
    (b : Fin d → ZMod p) (hb : ∀ i, ev b (a i) = 0)
    (z : Fin d → ℤ) (hz : cast d z ∈ rowSpace a) : ev b z = 0 := by
  obtain ⟨P⟩ := Short.exists_pivot a ha
  have hs : P.D < p := lt_of_le_of_lt
    (P.D_le.trans (Short.height_le_bound.trans (Short.bound_le hn hd le_rfl))) hl
  have hnz : (P.D:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ p).not.mpr
    (fun h => hs.not_ge (Nat.le_of_dvd P.D_pos h))
  have h := Short.Rank.eval_projection P b z
  rw [projected_zero P z hz] at h
  simp only [hb,smul_zero,sum_const_zero,sub_zero,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp (h.symm.trans (by simp [ev]))).resolve_left hnz

#print axioms projected_zero
#print axioms row_saturation

end Cyclic.Orders.Joint.Reclose
end
