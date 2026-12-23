import OrdersPilotAxis012
import OrdersPilotAxis021
import OrdersPilotAxis102
import OrdersPilotAxis120
import OrdersPilotAxis201
import OrdersPilotAxis210

noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open NearFour.Slope (Gap)

namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} (X : Q.Clocks W k)

def tasks : Fin 6 → Pilot.Task (Fin B.count → ℝ) Q.U W (2^(B.length+(l+1)+1+1))
    (B.count*(B.n+1)) (B.b+B.n) k Q.D :=
  ![X.task012,X.task021,X.task102,X.task120,X.task201,X.task210]

theorem six (b : ℕ) (hb : 1 ≤ b) (C count : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ A : ℕ, ∃ J N : ℕ, 1 ≤ J ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h} {Q : Chosen B r l}
      {W : Submodule ℝ (Vec Q.d)} {R : ℝ},
      B.count = count →
      (2^(t^b))^2 < p → B.count*(B.n+1) ≤ A*t^b → B.b+B.n ≤ A*t^b →
      eps (C*t^b) ≤ pr Q.D →
      Gap Q.U W R → 3*((2:ℝ)^(k+1)*(2^(B.length+(l+1)+1+1)+2^(B.length+(l+1)+1+1))) ≤ R →
      2^(k+1) ≤ p →
    ∀ X : Q.Clocks W k,
      ∃ E, (∀ z, E z → Q.D z) ∧ eps (K*t^b) ≤ pr E ∧
        ∀ i, Pilot.Fits (X.tasks i) A J K t b E := by
  obtain ⟨K,hK,H₀⟩ := Pilot.many (V:=Fin count → ℝ) 6 b hb C
  refine ⟨K,hK,fun A => ?_⟩
  obtain ⟨J,N,hJ,H⟩ := H₀ A
  refine ⟨J,N,hJ,?_⟩
  intro t ht hn p u h r l k _ B Q W R he hp hd hm hQ hg hr hP X
  subst count
  exact H t ht hn hp hd hm (fun _ h => h) hQ hg hr hP X.tasks

#print axioms six
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
