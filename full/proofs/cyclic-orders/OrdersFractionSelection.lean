import OrdersFractionSelectionCost

/-! Resolve the full moderate tuple on both axes.
The visible lifts become Freiman on the supported labels
before retaining a single alphabet of unsplit words. -/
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
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale] {E : ZMod p × ZMod p → Prop}


set_option maxHeartbeats 1700000 in
theorem select_raw (A : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, A ≤ B ∧ ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], N ≤ p →
    ∀ {r s d : ℕ} (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
    Tall.Normal A t D Z Y Q f → Separate D f →
    ∃ E, (∀ z, E z → D z) ∧ eps (9*(B*t^labelExp)+1) ≤ pr E ∧
    ∃ (r' s' : ℕ) (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
      Lifts (B*t^labelExp) Z' ∧ Lifts (B*t^labelExp) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
      Freiman (fun x => ∃ y, E (x,y)) Z' ∧ Freiman (fun y => ∃ x, E (x,y)) Y' ∧
      ∃ R : Raw B t E Z' Y' f, Separate E R.z ∧ ∃ S : Finset (Fin R.l → ℤ),
        S.card ≤ 2^(menuCost B*t^entropyExp) ∧ ∀ x y, E (x,y) → R.z x y ∈ S := by
  obtain ⟨K,hK,h⟩ := Tall.resolve A hA
  let B := A+K
  have ha : A ≤ B := Nat.le_add_right _ _
  have hk : K ≤ B := Nat.le_add_left _ _
  refine ⟨B,ha,fun t ht => ?_⟩
  obtain ⟨N,hN⟩ := h t ht
  refine ⟨N,?_⟩
  intro p _ hp r s d D Z Y Q f hF hf
  obtain ⟨T,hT,hm,r',s',Z',Y',hz,hy,hZ,hY,hread⟩ := hN hp D Z Y Q f hF
  have hn : 2 ≤ B*t^labelExp := (ht.trans (Nat.le_self_pow (by have := Tall.label_lower;omega) t)).trans
    (Nat.le_mul_of_pos_left _ (hA.trans ha))
  have hu := Nat.mul_le_mul_right (t^labelExp) hk
  have hz' := hz.mono hu
  have hy' := hy.mono hu
  obtain ⟨V,hV,hv,hzv,hyv⟩ := Thin.visible hn ((eps_le hu).trans hm) hz' hy'
  obtain ⟨R⟩ := raw ht (hF.size.trans (Nat.mul_le_mul_right _ ha)) (hread.enlarge hk)
  have hsub : ∀ z, V z → D z := fun z hv => hT z (hV z hv)
  have h₁ := Nat.mul_le_mul_right (t^labelExp) ha
  obtain ⟨E,hE,he,hs,S,hc,hmem⟩ := (R.restrict hV).retain hv (restrict_pair hf hsub) hzv hyv
    (fun x => (hF.rows x).restrict (fun y h => hsub _ h) h₁)
    (fun y => (hF.cols y).restrict (fun x h => hsub _ h) h₁)
  refine ⟨E,fun z hz => hsub _ (hE z hz),he,r',s',Z',Y',hz',hy',hZ,hY,?_,?_,
    (R.restrict hV).restrict hE,hs,S,hc.trans (Nat.pow_le_pow_right (by decide)
      (menu_cost ht hz'.size hy'.size)),hmem⟩
  · have hu (x) (hx : ∃ y, E (x,y)) : ∃ y, V (x,y) := ⟨_,hE _ hx.choose_spec⟩
    exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hzv _ _ _ _ (hu _ h₁) (hu _ h₂) (hu _ h₃) (hu _ h₄)
  · have hu (y) (hy : ∃ x, E (x,y)) : ∃ x, V (x,y) := ⟨_,hE _ hy.choose_spec⟩
    exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hyv _ _ _ _ (hu _ h₁) (hu _ h₂) (hu _ h₃) (hu _ h₄)

#print axioms select_raw

end Cyclic.Orders.Joint.Fraction
end
