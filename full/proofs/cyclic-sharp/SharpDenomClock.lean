import SharpDenomClockKernel
import SharpCoordClock

/-! On a fixed clock fibre the competitor sees only one value of the
suspended polynomial. This costs exactly the dimension of J. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Module
open Control.Period (H)
open scoped Classical
set_option autoImplicit false
variable {d e r : ℕ} {G : Model d} {J : Model e}

namespace ClockKernel

variable (ψ : G.Hom (H J))

def zeroClock : Subgroup G.Point where
  carrier := {x | tick J (ψ.toFun (G.ofVec.symm x)) = 0}
  one_mem' := by
    change tick J (ψ.toFun 0) = 0
    rw [ψ.zero]
    exact map_zero (tickLin J)
  mul_mem' := by
    intro x y hx hy
    change tick J (ψ.toFun (G.mul (G.ofVec.symm x) (G.ofVec.symm y))) = 0
    rw [ψ.mul,tick_mul,show tick J (ψ.toFun (G.ofVec.symm x)) = 0 from hx,zero_add]
    exact hy
  inv_mem' := by
    intro x hx
    let a := G.ofVec.symm x
    have he := tick_mul J (ψ.toFun (G.inv a)) (ψ.toFun a)
    rw [← ψ.mul,G.inv_mul,ψ.zero,show tick J (ψ.toFun a) = 0 from hx,add_zero] at he
    exact he.symm.trans (map_zero (tickLin J))

theorem zeroClock_mem (x : Vec d) :
    G.ofVec x ∈ zeroClock ψ ↔ tick J (ψ.toFun x) = 0 := Iff.rfl

def evaluate (t : ℝ) : zeroClock ψ →* J.Point where
  toFun x := J.ofVec (atTime J t (ψ.toFun (G.ofVec.symm x.val)))
  map_one' := by
    change J.ofVec (atTime J t (ψ.toFun 0)) = J.ofVec 0
    rw [ψ.zero]
    exact congrArg J.ofVec (map_zero (atTimeLin J t))
  map_mul' x y := by
    change J.ofVec (atTime J t (ψ.toFun (G.mul (G.ofVec.symm x.val) (G.ofVec.symm y.val)))) =
      J.ofVec (J.mul (atTime J t (ψ.toFun (G.ofVec.symm x.val)))
        (atTime J t (ψ.toFun (G.ofVec.symm y.val))))
    rw [ψ.mul,atTime_mul J t _ _ y.property]

end ClockKernel

open ClockKernel

theorem clock_center (hr : 0 < r) (π : G.Hom (model r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (he : e < dim r)
    (hs : ∀ x : Vec (dim r), ∃ y, tick J (ψ.toFun y) = 0 ∧ (model r).Agree 2 (π.toFun y) x)
    (t c : ℝ) : ∃ x, π.toFun x = center r c ∧ tick J (ψ.toFun x) = 0 ∧
      atTime J t (ψ.toFun x) = 0 := by
  obtain ⟨A,hA⟩ := (Joint.filtered π).linearize hπ
  obtain ⟨L,hL⟩ := (Joint.filtered ψ).linearize hψ
  let U := ((tickLin J).comp L).ker
  let P := (Joint.filtered π).groupMap.comp (zeroClock ψ).subtype
  let B := (atTimeLin J t).comp L
  have hu (x) : G.ofVec x ∈ zeroClock ψ ↔ G.log x ∈ U := by
    rw [zeroClock_mem,LinearMap.mem_ker,LinearMap.comp_apply,← hL,tickLin_apply,tick_log]
  have hp (x : zeroClock ψ) :
      (model r).log ((model r).ofVec.symm (P x)) = A (G.log (G.ofVec.symm x.val)) :=
    hA (G.ofVec.symm x.val)
  have hv (x : zeroClock ψ) :
      J.log (J.ofVec.symm (evaluate ψ t x)) = B (G.log (G.ofVec.symm x.val)) := by
    unfold B
    rw [LinearMap.comp_apply,← hL,
      atTimeLin_apply,atTime_log J t x.property]
    rfl
  have hh (y : Vec (dim r)) :
      ∃ x : zeroClock ψ, (model r).Agree 2 ((model r).ofVec.symm (P x)) y := by
    obtain ⟨x,hx,hxy⟩ := hs y
    exact ⟨⟨G.ofVec x,hx⟩,hxy⟩
  obtain ⟨x,hx,hz⟩ := reach (zeroClock ψ) U P (evaluate ψ t) A B hr he hu hp hv hh c
  exact ⟨G.ofVec.symm x.val,(model r).ofVec.injective hx,x.property,J.ofVec.injective hz⟩

#print axioms ClockKernel.evaluate
#print axioms clock_center
end Cyclic.Sharp.Obstruction
end
