import OrdersFractionSeparate

/-! Keep one tuple with both the joint alphabet
bound and the separate Freiman law. The whole system of
equations survives on the retained domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale]
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
variable {h : ℕ} (R : Raw A t D Z Y f)


omit [Tall.Scale] in
lemma restrict_pair {V : Type} [AddCommGroup V] {g : ZMod p → ZMod p → V}
    {E : ZMod p × ZMod p → Prop} (h : Separate D g) (he : ∀ z, E z → D z) :
    Separate E g :=
  ⟨fun x _ _ _ _ ha hb hc hd => h.1 x _ _ _ _ (he _ ha) (he _ hb) (he _ hc) (he _ hd),
    fun y _ _ _ _ ha hb hc hd => h.2 y _ _ _ _ (he _ ha) (he _ hb) (he _ hc) (he _ hd)⟩

theorem Raw.retain [NeZero p] (hd : eps h ≤ pr D) (hf : Separate D f)
    (hz : Freiman (fun x => ∃ y, D (x,y)) Z) (hy : Freiman (fun y => ∃ x, D (x,y)) Y)
    (h₁ : ∀ x, LineRank n (fun y => D (x,y)) (f x))
    (h₂ : ∀ y, LineRank n (fun x => D (x,y)) (fun x => f x y)) :
    ∃ E, (∀ z, E z → D z) ∧ eps (h+1) ≤ pr E ∧ Separate E R.z ∧
      ∃ S : Finset (Fin R.l → ℤ), S.card ≤ 2^(2*((A*t^wordExp+2)*(n+max r s))+h+1) ∧
      ∀ x y, E (x,y) → R.z x y ∈ S := by
  obtain ⟨S,hs,he⟩ := R.alphabet hd h₁ h₂
  exact ⟨_,fun _ h => h.1,he,restrict_pair (R.separate hf hz hy) (fun _ h => h.1),
    S,hs,fun _ _ h => h.2⟩

#print axioms restrict_pair
#print axioms Raw.retain

end Cyclic.Orders.Joint.Fraction
end
