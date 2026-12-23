import OrdersCrossingCost

/-! At every sufficiently large prime the full signed
update uses the stated lengths and power, with no further
estimates on the numerical parameters as hypotheses. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ} [Fact (Nat.Prime p)]
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)


instance filterLength_ne (m : ℕ) : NeZero (filterLength m) :=
  ⟨by unfold filterLength; positivity⟩

instance sampleLength_ne (m J : ℕ) : NeZero (sampleLength m J) :=
  ⟨by unfold sampleLength; positivity⟩

def TestList.step (L : TestList p (r+1) I) (σ : Equiv.Perm (Fin (r+1)))
    (m J : ℕ) (d : Draw p) (q : ZMod p) :=
  L.move σ (filterLength m) (sampleLength m J) (powerSize (16*m+5) J) d q

theorem TestList.step_gain {f : ZMod p → ℂ} (L : TestList p (r+1) I)
    (σ : Equiv.Perm (Fin (r+1))) (hf : Bdd f) (hm : Fintype.card (I × I) ≤ 2^J)
    (hp : sampleLength m J ≤ p)
    (hs : eps m ≤ (𝔼 v, avg f v * conj (L.test v)).re) :
    ∃ d q, eps (moveCost m) ≤ (𝔼 v, avg f v * conj ((L.step σ m J d q).test v)).re := by
  obtain ⟨d,q,hq⟩ := L.move_gain f σ (dyadic_tuning m hm hp) hf (eps_pos m).le hs
  rw [dyadic_gain] at hq
  exact ⟨d,q,hq⟩

#print axioms TestList.step_gain

end Cyclic.Orders.Joint.Crossing
end
