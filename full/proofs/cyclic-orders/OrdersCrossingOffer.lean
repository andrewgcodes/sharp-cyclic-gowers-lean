import OrdersCrossingReadout

/-! The only list data needed before choosing the final
test are a sparse comparison and one shared observation
of the sampled public entries. The weight, proper factors
and privately chosen indices have no geometric hypotheses. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
variable {A C : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}


structure Comparison (d A n : ℕ) (E : X p (d+1) → Prop)
    (ξ : X p (d+1) → ZMod p) (V : I → X p (d+1) → ZMod p → ℂ) where
  unit : ∀ i v, Bdd (V i v)
  index : X p (d+1) → I
  weight : X p (d+1) → ℂ
  bounded : Bdd weight
  faces : Fin (d+1) → X p (d+1) → ZMod p → ℂ
  proper : omitFactors faces
  mark : X p (d+1) × ZMod p → Prop
  dense : eps (A*n) ≤ Cube.pr mark
  accurate : ∀ v t, mark (v,t) → E v ∧
    ‖decorated weight (chooseAt V index) faces v t - chi (ξ v) t‖ ≤ eps (A*n+4)

theorem Swept.readout [Fintype I] (h : Swept d n F E ξ)
    (hn : 1 ≤ n) (hp : 2^(A*n+3) < p) (hq : 2^(publicRate d A*n^2) ≤ p)
    (hj : Fintype.card I ≤ 2^(A*n^2)) (hc : Comparison d A n E ξ V)
    (hv : OnCorners d A C n V) : Readout d (publicRate d A+C) n F := by
  have hsize := (public_scale d A hn).2.2.trans hq
  obtain ⟨j,hj₁,hj₂,b,c,ht⟩ := h A V hc.unit hc.index hj hc.weight hc.bounded
    hc.faces hc.proper hp hsize hc.mark hc.dense hc.accurate
  exact ht.readout hn hj₁ hj₂ hv

def Offers (d A C n : ℕ) (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p) : Prop :=
  ∃ (I : Type) (inst : Fintype I) (V : I → X p (d+1) → ZMod p → ℂ),
    @Fintype.card I inst ≤ 2^(A*n^2) ∧ Nonempty (Comparison d A n E ξ V) ∧
      OnCorners d A C n V

theorem Swept.of_offer (h : Swept d n F E ξ)
    (hn : 1 ≤ n) (hp : 2^(A*n+3) < p) (hq : 2^(publicRate d A*n^2) ≤ p)
    (ho : Offers d A C n E ξ) : Readout d (publicRate d A+C) n F := by
  obtain ⟨I,inst,V,hj,⟨hc⟩,hv⟩ := ho
  let _ : Fintype I := inst
  exact h.readout hn hp hq hj hc hv

#print axioms Swept.readout
#print axioms Swept.of_offer

end Cyclic.Orders.Joint.Crossing
end
