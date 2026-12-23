import OrdersProbeControlled

/-! The references and the retained domain are common to all
subsequent evaluations. There is one image bound per direction
and no limit on the number of chosen relations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Cyclic.Orders.Joint.Response (Point Board)
variable {a b d : ℕ}

def Handles (S : Finset (ZMod p →+ Space U W))
    (b : ℕ) (D : ℝ) (d l : ℕ) (k : ZMod p) :=
  ∀ {X : Type} (Q : X → ZMod p →+ Space U W),
    (∀ x, Testable S b (Q x)) → (∀ x, Close (step U W) D (Q x k)) →
    Net U W (d*(D+D)) (d*(l+1)) Q

theorem references {E : Point (ZMod p) → Prop}
    (S : Fin 3 → Finset (ZMod p →+ Space U W))
    (hs : ∀ i, Controlled (S i) a b n d) (hD : 0 ≤ D)
    (he : eps l ≤ pr E) (hp : 2^(loss (loss (loss l))+1) ≤ p) :
    let c := loss (loss (loss l))
    ∃ u v : Point (ZMod p), eps c ≤ pr (allCorners E u v) ∧
      ∀ i, Board.label i v - Board.label i u ≠ 0 ∧
        Handles (S i) b D d (a+(c+1)) (Board.label i v - Board.label i u) := by
  intro c
  choose T ht hT using fun i => test (hs i) hD (a+(c+1))
  obtain ⟨u,v,h,h₁,h₂,h₃⟩ := triple E he T ht hp D
  have hV (i : Fin 3) :
      Valid (T i) D (a+(c+1)) (Board.label i v - Board.label i u) := by
    fin_cases i
    · exact h₁
    · exact h₂
    exact h₃
  exact ⟨u,v,h,fun i => ⟨(hV i).1,fun Q => hT i _ (hV i) Q⟩⟩

#print axioms references
end Cyclic.Orders.Joint.Probe
end
