import OrdersApexExactFourRelativeDefs
import OrdersPartnersExactFourIntegrateDefs
import OrdersPeel

/-! Keep the same dyadic parameter through extraction, symmetry and
integration. Only the constants change, and the auxiliary prime
threshold is chosen after both later stages are fixed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open scoped Classical BigOperators
set_option autoImplicit false

private lemma widen {p d a b : ℕ} {A : Finset (ZMod p × ZMod p)} {U : Fin d → ZMod p}
    (h : Covered a (p*2^a) A U) (hle : a ≤ b) : Covered b (p*2^b) A U := by
  obtain ⟨T,hT,hc⟩ := h
  refine ⟨T,hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)),?_⟩
  intro z hz
  obtain ⟨t,ht,he,hb⟩ := hc z hz
  exact ⟨t,ht,he,hb.mono hle⟩

theorem quadratic_of (hr : RelativeGraph) (hs : SkewStep) (hi : Integrate) :
    QuadraticReturn := by
  intro A hA
  obtain ⟨B,_,H⟩ := hr A hA
  obtain ⟨C,hC,K⟩ := hs (max A B) (hA.trans (le_max_left _ _))
  obtain ⟨D,hD,I⟩ := hi C hC
  refine ⟨D,hD,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := K n hn
  obtain ⟨Q,hQ⟩ := I n hn
  refine ⟨max P Q,?_⟩
  intro p _ hp d hd f U S hf hbox hmass
  obtain ⟨E,ξ,hE,hrow,hplus,hminus⟩ := H n hn hd f U S hf hbox hmass
  have ha : A*n ≤ max A B*n := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hb : B*n ≤ max A B*n := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hu : ∀ x ∈ S, InBox U (max A B*n) x := by
    intro x hx
    obtain ⟨u,hb',he⟩ := hbox x hx
    exact ⟨u,fun i => (hb' i).trans (Nat.pow_le_pow_right (by decide) ha),he⟩
  obtain ⟨d',hd',r,hr',V,u,b,hv⟩ := hP (le_of_max_le_left hp)
    (hd.trans (Nat.mul_le_mul_right _ (le_max_left _ _))) f U S hf hu E ξ
    ((eps_le hb).trans hE) (fun x hx => (eps_le hb).trans (hrow x hx))
    ⟨widen hplus hb,widen hminus hb⟩
  exact hQ (le_of_max_le_right hp) hd' hr' f V u b hf hv

#print QuadraticReturn
#check quadratic_of
#print axioms quadratic_of
end Cyclic.Orders.NearFour.Exact
end
