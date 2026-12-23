import OrdersArityFreeze

/-! Apply the full rectangle bound on the selected
graph after using its mask for positivity. The remaining
signal is the original derivative and the test has no
proper factors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}
variable {n m : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop}
    {ξ : X p (d+1) → ZMod p}


theorem Selected.signed_remove (h : Selected d n F E ξ)
    (hf : Gowers.Glue.unit F) (V : X p (d+1) → ZMod p → ℂ)
    {B : Fin (d+1) → X p (d+1) → ZMod p → ℂ} (hb : omitFactors B)
    (w : X p (d+1) → ℂ) (hw : Bdd w)
    (hc : eps m ≤ 𝔼 v, if E v then (w v * hat (withFactors V B v) (ξ v)).re else 0) :
    ∃ b c, eps ((n+m*2)*2^(d+1)) ≤
      𝔼 u, cleanScore (fun x => (F x:ℂ)) V b u c := by
  have hF : Bdd (fun x => (F x:ℂ)) := fun x => by simpa using hf x
  have hm := h.signed _ w hw (eps_pos m).le hc
  rw [eps_pow,Ordered.eps_add',eps_pow]
  exact remove_factors hF V hb (mul_nonneg (eps_pos _).le (sq_nonneg _)) hm

#print axioms Selected.signed_remove

end Cyclic.Orders.Joint.Arity
end
