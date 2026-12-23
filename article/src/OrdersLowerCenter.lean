import OrdersLowerKernel

/-! On a fixed clock fibre the competitor sees only one value of the
suspended polynomial. This costs exactly the dimension of J. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Module
open Period (H tick tick_mul)
open scoped Classical
set_option autoImplicit false
open Sharp (Z)
variable {d e m r : ℕ} {G : Model d} {J : Model e}

namespace ClockKernel

variable (ψ : G.Hom (H J))

def zeroClock : Subgroup G.Point where
  carrier := {x | tick J (ψ.toFun (G.ofVec.symm x)) = 0}
  one_mem' := by
    change tick J (ψ.toFun 0) = 0
    rw [ψ.zero]
    exact Period.tick_zero J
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
    exact he.symm.trans (Period.tick_zero J)

theorem zeroClock_mem (x : Vec d) :
    G.ofVec x ∈ zeroClock ψ ↔ tick J (ψ.toFun x) = 0 := Iff.rfl

def evaluate (t : ℝ) : zeroClock ψ →* J.Point where
  toFun x := J.ofVec (atTime J t (ψ.toFun (G.ofVec.symm x.val)))
  map_one' := by
    change J.ofVec (atTime J t (ψ.toFun 0)) = J.ofVec 0
    rw [ψ.zero]
    exact congrArg J.ofVec (Period.atTime_zero J t)
  map_mul' x y := by
    change J.ofVec (atTime J t (ψ.toFun (G.mul (G.ofVec.symm x.val) (G.ofVec.symm y.val)))) =
      J.ofVec (J.mul (atTime J t (ψ.toFun (G.ofVec.symm x.val)))
        (atTime J t (ψ.toFun (G.ofVec.symm y.val))))
    rw [ψ.mul,atTime_mul J t _ _ y.property]

end ClockKernel

open ClockKernel

theorem clock_center (hm : 1 ≤ m) (hr : 1 ≤ r) (π : G.Hom (model m r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (he : e < dim m r)
    (hs : ∀ x : Vec (dim m r), ∃ y, tick J (ψ.toFun y) = 0 ∧ (model m r).Agree 2 (π.toFun y) x)
    (t c : ℝ) : ∃ x, π.toFun x = center m r c ∧ tick J (ψ.toFun x) = 0 ∧
      atTime J t (ψ.toFun x) = 0 := by
  obtain ⟨A,hA⟩ := π.linearize hπ
  obtain ⟨L,hL⟩ := ψ.linearize hψ
  let U := ((tickLin J).comp L).ker
  let P := (Joining.groupMap π).comp (zeroClock ψ).subtype
  let B := (atTimeLin J t).comp L
  have hu (x) : G.ofVec x ∈ zeroClock ψ ↔ G.log x ∈ U := by
    rw [zeroClock_mem,LinearMap.mem_ker,LinearMap.comp_apply,← hL,tickLin_apply,tick_log]
  have hp (x : zeroClock ψ) :
      (model m r).log ((model m r).ofVec.symm (P x)) = A (G.log (G.ofVec.symm x.val)) :=
    hA (G.ofVec.symm x.val)
  have hv (x : zeroClock ψ) :
      J.log (J.ofVec.symm (evaluate ψ t x)) = B (G.log (G.ofVec.symm x.val)) := by
    unfold B
    rw [LinearMap.comp_apply,← hL]
    exact atTime_log J t x.property
  have hh (y : Vec (dim m r)) :
      ∃ x : zeroClock ψ, (model m r).Agree 2 ((model m r).ofVec.symm (P x)) y := by
    obtain ⟨x,hx,hxy⟩ := hs y
    exact ⟨⟨G.ofVec x,hx⟩,hxy⟩
  obtain ⟨x,hx,hz⟩ := reach (zeroClock ψ) U P (evaluate ψ t) A B hm hr he hu hp hv hh c
  exact ⟨G.ofVec.symm x.val,(model m r).ofVec.injective hx,x.property,J.ofVec.injective hz⟩

#print axioms ClockKernel.evaluate
#print axioms clock_center
end Cyclic.Orders.Nil.Lower
end
