import OrdersProbe

/-! Every evaluation of a field combination of admissible
relations lies in the same list of translates. The errors in
the two reference equations are charged once per integral
relation, before taking the field span. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step real)
open Denom.Exact (IBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Cyclic.Orders.Joint.Response (Point Board)
open Menu (eval cost)
variable {u h B l d b j : ℕ}
  {A : Board p ℝ u h} (Q : A.Chosen B l) {W' : Submodule ℝ (Vec Q.d)}

def admissible (i : Fin 3) (z z' : Point (ZMod p)) (D : ℝ)
    (S : Finset (ZMod p →+ Space Q.U W')) (b : ℕ)
    (f : ZMod p →+ Space Q.U W') :=
  ∃ (J : Type) (_ : Fintype J) (e : J → Fin A.count → ℝ) (w : J → ℤ)
    (P : J → ZMod p →+ Space Q.U W'),
    cost w ≤ 2^b ∧ eval e w = 0 ∧
    (∀ t, P t ∈ S) ∧ (∀ t, A.eligible i (Board.label i z) (e t)) ∧
    (∀ t, A.eligible i (Board.label i z') (e t)) ∧
    (∀ t, Close (step Q.U W') D
      (real Q.U W' (Q.C i (Board.label i z) (e t)-Q.C i (Board.label i z') (e t)) -
        P t (Board.label i z-Board.label i z'))) ∧ eval P w = f

def allRelations (i : Fin 3) (z z' : Point (ZMod p)) (D : ℝ)
    (S : Finset (ZMod p →+ Space Q.U W')) (b : ℕ) :=
  fun f : Subtype (admissible Q i z z' D S b) => f.val

def tolerance (l b : ℕ) (D : ℝ) := (2:ℝ)^(l+1)+2^b*D

theorem subspace (i : Fin 3) (z z' : Point (ZMod p)) (hz : Q.D z) (hz' : Q.D z')
    (hD : 0 ≤ D) (hb : b+A.bits ≤ B)
    (S : Finset (ZMod p →+ Space Q.U W'))
    (hc : Handles S b (tolerance l b D) d j (Board.label i z-Board.label i z')) :
    Net Q.U W' (d*(tolerance l b D+tolerance l b D)) (d*(j+1))
      (allRelations Q i z z' D S b) := by
  refine hc _ ?_ ?_
  · rintro ⟨f,J,inst,e,w,P,hw,_,hS,_,_,_,he⟩
    exact ⟨J,inst,P,w,fun t _ => hS t,hw,he⟩
  rintro ⟨f,J,inst,e,w,P,hw,h₀,_,h₁,h₂,h₃,he⟩
  change Close _ _ (f _)
  rw [← he]
  exact (Check.relation Q i z z' hz hz' e w P hb hw h₀ h₁ h₂ h₃).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hD))

#print axioms subspace
end Cyclic.Orders.Joint.Probe
end
