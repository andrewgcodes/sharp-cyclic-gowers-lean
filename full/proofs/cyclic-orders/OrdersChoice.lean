import OrdersChoiceMenus

/-! Ten-endpoint responses for a genuinely partial domain. The
reference density, number of replicas, and chart constants
are fixed before the two word horizons. -/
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

open Scale (rangeD rate cap codeLength side)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 1600000 in
theorem first_return (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ ∀ W G : ℕ, ∃ K N : ℕ, 1 ≤ K ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V},
      eps (A*t^b) ≤ pr D → Separate3 D F →
      Nonempty (Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (G*t^b) (draws b) (K*t^(2*b+2)) D F) := by
  obtain ⟨C,L,hC,hL,H⟩ := prepare_reference (V:=V) b hb A ha
  refine ⟨C,L,hC,hL,fun W G => ?_⟩
  obtain ⟨K,N,H'⟩ := H (cap C W G (draws b)) (Scale.cap_pos ..)
  obtain ⟨N',hN'⟩ := Scale.threshold C (side C W G) (codeLength C W (draws b)) b hb
  refine ⟨rate C W G (draws b) K+1,max N N',Nat.succ_pos _,fun t ht hN => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN' t (le_of_max_le_right hN)
  obtain ⟨M,hM⟩ := H' t ht (le_of_max_le_left hN)
  let bound := rangeD C W (draws b) (t^b) (t^(b+1))
  refine ⟨max M (max (bound+1) (2^(C*t^b+3+1))),?_⟩
  intro p _ hp D F hd hf
  obtain ⟨hp₀,hp₁,hp₂⟩ := (show M ≤ p ∧ bound+1 ≤ p ∧ 2^(C*t^b+3+1) ≤ p by omega)
  obtain ⟨D₀,hD₀,_,hpre,H₀⟩ := hM hp₀ hd hf
  obtain ⟨P⟩ := hpre.families
  obtain ⟨d,hd',U,hU,hK⟩ := Scale.menus hb ht P h₁ h₂
  let Y := Menu.Draw p (t^b) (Scale.letters C W) (Scale.tags C W (draws b)) (t^(b+1))
  obtain ⟨r,Z,E,v,R,S,T,hr,_,⟨ref⟩,hdec,hsh,hprob⟩ := H₀ hd' (Law.unif Y) U
  have he (z) (hz : E z) : D z :=
    hD₀ _ (hsh z hz (⟨0,by unfold draws; omega⟩ : Fin (draws b))).1
  have hH : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have hm : t^b ≤ t^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine Scale.pack (A:=C) (W:=W) (G:=G) (x:=draws b) hH hm hp₁ hp₂ P U hU
    v R S T ref hdec hsh he r Z ?_ hprob
  exact fun σ => (hr σ).trans ((hK K).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

#print axioms first_return
end Cyclic.Orders.Joint.Response
end
