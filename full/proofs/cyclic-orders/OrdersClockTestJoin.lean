import OrdersClockTestSplit

/-! Concatenating two families adds the bit budgets.
The common multiplier is the product, and the same tag works for
every tested word length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



lemma Measured.join {Y : Type} {F : X → ZMod m → ℝ} {G : Y → ZMod m → ℝ}
    (h : Measured n W F) (h' : Measured k W G) :
    Measured (n+k) W (Sum.elim F G) := by
  obtain ⟨a,r,u,c,ha,ha',hu,hF⟩ := h
  obtain ⟨b,s,v,t,hb,hb',hv,hG⟩ := h'
  obtain ⟨tag,ht⟩ := (NearFour.Three.labels c).and (NearFour.Three.labels t)
  refine ⟨a*b,r+s,_,tag,Nat.mul_pos ha hb,by rw [pow_add];exact Nat.mul_le_mul ha' hb',
    hu.append hv,?_⟩
  intro w hw he j hj i
  obtain ⟨h₁,h₂⟩ := split he
  cases i with
  | inl x =>
    rw [mul_comm a b,mul_smul]
    exact rescale (hF w (ht w hw).1 h₁ j hj x) hb' (by omega)
  | inr y =>
    rw [mul_smul]
    exact rescale (hG w (ht w hw).2 h₂ j hj y) ha' (by omega)

theorem Measured.restrict {Y : Type} {F : X → ZMod m → ℝ} (h : Measured n W F)
    (g : Y → X) : Measured n W (F ∘ g) := by
  obtain ⟨a,r,u,c,ha,ha',hu,hF⟩ := h
  exact ⟨a,r,u,c,ha,ha',hu,fun w hw he j hj i => hF w hw he j hj (g i)⟩

theorem singleton {F : Unit → ZMod m → ℝ} (hh : Description n W (F ())) :
    Measured n W F := by
  obtain ⟨q,r,z,P,T,hq,hb,hz,hT,hf⟩ := hh
  obtain ⟨t,ht⟩ := hT.enforce
  refine ⟨q,r,z,t,hq,hb,hz,?_⟩
  rintro w hw he j hj ⟨⟩
  exact test_one hf (ht w hw) hj he

#print axioms Measured.join
#print axioms singleton
end Cyclic.Orders.Joint.Digits
end
