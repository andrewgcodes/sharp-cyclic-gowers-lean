import OrdersRadixSiteTest

/-! Test finitely many sites, supports and translations
with one progression on the high group. The distribution
of the sites can be chosen after all the hits are fixed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n K : ℕ} {D R : Low p → Prop} {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ}
  {A : Low p → ℂ}


theorem joint_probes [NeZero p] [Fact (Nat.Prime P)] [NeZero T] (μ : Law X)
    (ht : T ≤ P) (hε : 0 < ε) (hs : 32*(Fintype.card I:ℝ) ≤ T*(δ*ε^2))
    {C : I → ℕ} {D R : I → Low p → Prop} {β : I → Low p → ZMod P}
    {W : I → Low p → ZMod P → ℂ} {A : I → Low p → ℂ}
    (h : ∀ i, Measured (C i) n (D i) (β i) (R i) (W i) (A i))
    (b : X → I → Low p) (u : X → I → ZMod P)
    (hb : ∀ x, 0 < μ.mass x → ∀ i, R i (b x i)) :
    ∃ z : Seed P, 1-δ ≤ μ.probability (fun x =>
      ∀ i, ‖probe T z (testAt (W i) (β i) (b x i) (u x i)) -
        targetAt (A i) (β i) (b x i) (u x i)‖ ≤ ε) :=
  common_targets μ ht hε hs
    (F:=fun x i => testAt (W i) (β i) (b x i) (u x i))
    (A:=fun x i => targetAt (A i) (β i) (b x i) (u x i))
    (fun x _ i => (h i).bdd (b x i) (u x i)) (fun x hx i => (h i).mean (hb x hx i) (u x i))

#print axioms joint_probes

end Cyclic.Orders.Joint.Radix
end
