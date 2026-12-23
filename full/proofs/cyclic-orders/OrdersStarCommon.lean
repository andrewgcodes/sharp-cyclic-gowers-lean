import OrdersStarPair

/-! One class for all replicas, both measured pairs, and the
third term which vanishes already before differencing. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


variable {X L J I : Type} [Fintype L] [Fintype J] [Fintype I] {p n k : ℕ}

lemma Price.all {R : L → X → X → Prop} (h : ∀ i, Price n (R i)) :
    Price (n*Fintype.card L) (fun x y => ∀ i, R i x y) := by
  unfold Price at h
  choose f hf using h
  refine price_of (fun x i => f i x) (by rw [Fintype.card_fun,Fintype.card_fin,pow_mul])
    (fun x y e i => hf i x y (congrFun e i))

variable [Fact (Nat.Prime p)]

def Aligned {S : J → ZMod p → Prop}
    (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    (Z : ZMod p → I → ℝ) (j₀ : J) (t v : ZMod p) : Prop :=
  ∀ j, eval Z (u t j).coeff - eval Z (u v j).coeff =
    eval Z (u t j₀).coeff - eval Z (u v j₀).coeff

theorem replicas {S : J → ZMod p → Prop}
    (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    {r : L → Type} [∀ i, Fintype (r i)] (Z : ∀ i, ZMod p → r i → ℝ)
    (j₀ : J) (hr : ∀ i, Fintype.card (r i) ≤ n)
    (hz : ∀ i, ∃ a, RegularLift (Z i) a) (hb : ∀ i z, Bounded n (Z i z)) :
    Price (((k+n+1+2)*(Fintype.card J*n))*Fintype.card L)
      (fun t v => ∀ i, Aligned u (Z i) j₀ t v) := by
  apply Price.all (R:=fun i => Aligned u (Z i) j₀)
  intro i
  obtain ⟨a,ha⟩ := hz i
  have h := visible_price u (Z i) j₀ ha (hb i)
  exact h.weaken (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hr i))) (fun _ _ e => e)

#print axioms replicas
end Cyclic.Orders.Joint.Menu
end
