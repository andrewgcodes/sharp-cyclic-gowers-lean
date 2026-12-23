import OrdersStarTravel

/-! The same box contains the outputs of all the corrected
words using a given seed and ordered chart. In particular the
first displacement can change between corrections. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed mult)
open Denom.Exact (IBox)

namespace Plane
variable {V I H : Type} [AddCommGroup V] [Module ℝ V]
  [Fintype I] [DecidableEq I] [Fintype H]
  {p r s d n h m k b o t : ℕ} [Fact (Nat.Prime p)]
  {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

set_option maxHeartbeats 800000 in
theorem outputs (M : Plane p r s d n A q) (e : Index r s → I × H)
    (α : I → ZMod p) (σ : Seed p m h) (B K : ℕ)
    (hK : 2 ≤ K) (hB : b+k+o+t+3+2*n ≤ B*K) (hh : h ≤ 2^o)
    (hr : (B+6)*(price I H h+((r+1)*(s+1)+(d+d))) + 1 ≤ (2^K)^3) :
    ∃ d' ≤ (B+6)*(price I H h+((r+1)*(s+1)+(d+d))), ∃ U : Fin d' → V,
    ∀ {J : Type} [Fintype J] {S : J → ZMod p → Prop} {w : J → ℤ}
      {a a₀ : ZMod p} {T : ZMod p → Prop}
      (C : Correction S w a a₀ k T (mult σ.1))
      (c : Dilation.Strings (2^t) h) (j₀ : J)
      (z : J × ZMod p → ZMod p × ZMod p) (Z : ZMod p → I → ℝ)
      (Y : J → H → ℝ),
      cost w ≤ 2^b → (∀ j, w j ≠ 0 → S j a ∧ S j a₀) →
      (∀ y, Function.uncurry S y → A (z y)) →
      (∀ y, M.T (z y) = pull e (times (Z y.2) (Y y.1))) →
      C.l-C.m = Dilation.code σ.2 c →
      RegularLift Z α → (∀ x, Bounded n (Z x)) →
      (∀ t v, T t → T v → Aligned C.u Z j₀ t v) →
      Integral (eval Y w) → (∀ j, Bounded n (Y j)) →
      IBox (8*K) U (C.result (fun j a => Function.uncurry q (z (j,a)))) := by
  obtain ⟨d',hd',U,_,H'⟩ := M.uniform e α σ B K hK hB hr
  refine ⟨d',hd',U,?_⟩
  intro J _ S w a a₀ T C c j₀ z Z Y hw hs hA hT he hZ hz ha hi hy
  obtain ⟨h₁,h₂⟩ := C.travel j₀ Z Y ha
  obtain ⟨hf,hg⟩ := C.support hs
  obtain ⟨hu,hv⟩ := C.bounds hw
  have hbound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show b+k+2 ≤ b+k+o+t+3 by omega)
  have hx := C.initial_reads j₀ hZ
  have hc := C.delta_reads j₀ hZ C.l C.m
  rw [he] at hx hc
  have hz' : M.T ∘ z = fun y => pull e (times (Z y.2) (Y y.1)) := funext hT
  refine H' z z C.first C.second (hu.trans hbound) (hv.trans hbound)
    (fun y h => hA y (hf y h)) (fun y h => hA y (hg y h))
    c _ _ _ hh (by omega) hx hc (C.delta_bound j₀ hz C.l C.m) hi (eval_bounded (fun j _ => hy j) hw) ?_ ?_
  · rw [hz',sum_pull,h₁]
  rw [hz',sum_pull,h₂]

#print axioms outputs
end Plane
end Cyclic.Orders.Joint.Menu
end
