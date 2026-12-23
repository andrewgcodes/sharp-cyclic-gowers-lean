import OrdersFractionAssemble

/-! Fractional reduction of an integral vector projection
with genuine separate Freiman identities on its actual
pair domain. The unreduced coordinates need no such law. -/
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
variable [Tall.Scale] {E : ZMod p × ZMod p → Prop} {g : ZMod p → ZMod p → Vec m}
variable {r' s' K : ℕ} {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'}


set_option maxHeartbeats 2700000 in
theorem compress (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], N ≤ p → ∀ {r s d m : ℕ}
      (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
      (Q : Fin d → BiAffine r s) (v : ZMod p → ZMod p → Vec d) (L : Vec d →ₗ[ℝ] Vec m),
      eps (A*t^labelExp) ≤ pr D → Separate D (fun a x => L (v a x)) →
      Lifts (A*t^labelExp) Z → Lifts (A*t^labelExp) Y → d ≤ A*t^wordExp →
      (∀ x, integral x → integral (L x)) →
      (∀ a x, D (a,x) → ∀ i, |v a x i| ≤ (2:ℝ)^(A*t^labelExp)) →
      (∀ a x, D (a,x) → ∀ i, ∃ z : ℤ, v a x i - (Q i).eval (Z a) (Y x) = z) →
      ∃ E, (∀ z, E z → D z) ∧ eps (C*t^labelExp) ≤ pr E ∧
        Nonempty (Certificate C t E Z Y (fun x y => L (v x y))) := by
  obtain ⟨H,hH,hf⟩ := vector_frame A hA
  obtain ⟨B,hB,hb⟩ := select_raw H hH
  let C := A + price B
  refine ⟨C,Nat.le_add_right _ _,fun t ht => ?_⟩
  obtain ⟨N,hN⟩ := hb t ht
  refine ⟨N,?_⟩
  intro p _ hp r s d m D Z Y Q v L hD hs hz hy hd hl hv hc
  obtain ⟨D₀,h₀,K,hK,l,U,F,J,hJ,hsep,hF⟩ := hf t ht D Z Y Q v L hD hs hz hy hd hl hv hc
  obtain ⟨D₁,h₁,hm,r',s',Z',Y',hX,hV,hz',hy',hx,hy₁,R,hR,S,hS,hmem⟩ :=
    hN hp D₀ Z Y _ _ hF (Tall.ordinary_separate F t hsep)
  have hsub : ∀ z, D₁ z → D z := fun z h => h₀ z (h₁ z h)
  have hbd (x y) (h : D₁ (x,y)) : ‖v x y‖ ≤ (2:ℝ)^(A*t^labelExp) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hv x y (hsub _ h) i
  have hsize : d ≤ B*t^wordExp := hd.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨E,hE,he,hcert⟩ := assemble (D:=D₁) (g:=fun x y => L (v x y)) (f:=v)
    ht (show K ≤ B by omega) hsize hm hX hV hz' hy' hx hy₁ F J
    (fun x y => hJ (v x y)) (restrict_pair hsep h₁) hbd Q
    (fun x y h => hc x y (hsub _ h)) R hR S hS hmem
  have hpC : price B ≤ C := Nat.le_add_left _ _
  exact ⟨E,fun z h => hsub z (hE z h),(eps_le (Nat.mul_le_mul_right _ hpC)).trans he,
    hereditary (fun _ h => h) hpC hcert⟩

#print axioms compress

end Cyclic.Orders.Joint.Fraction
end
