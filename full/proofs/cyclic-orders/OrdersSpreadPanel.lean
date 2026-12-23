import OrdersSpreadFixed

/-! Capture on a frozen slice in split coordinates.
One application costs a bounded increase in density and a fourth
power of the current scale in the logarithm of the sum count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



variable {W : Fin d → ℝ}
    {P : Shape m l → Shape r l → Prop}
    {F : Shape m l → Shape r l → ℝ}

theorem flat_capture (h : Captures s N c) (hs : m+r=s)
    (hN : N ≤ n) (hn : 2 ≤ n) (hl : l ≤ n^2) (hd : d ≤ n^3) (he : e ≤ n)
    (hp : eps n ≤ pr (Function.uncurry P))
    (hF : panel n ((boxBalls e W).near 1) P F) :
    ∃ A, Cost n (c*n^4) A ∧ eps (c*n) ≤ pr (fun x : Shape m l × Shape r l =>
      P x.1 x.2 ∧ A (F x.1 x.2)) := by
  subst s
  let σ : Shape (m+r) l ≃ Shape m l × Shape r l := (Fin.appendEquiv m r).symm
  have hP := hp.trans_eq (Completion.iso σ (Function.uncurry P)).symm
  obtain ⟨A,hA,hμ⟩ := h hN hn hl hd he W _ _ hP hF.flat
  refine ⟨A,hA,hμ.trans_eq ?_⟩
  exact Completion.iso σ (fun x => P x.1 x.2 ∧ A (F x.1 x.2))

def Peel (m r N c : ℕ) :=
  ∀ {n l d e a J : ℕ}, N ≤ n → 2 ≤ n → l ≤ n^2 → d ≤ n^3 → e ≤ n → a ≤ n →
  ∀ (W : Fin d → ℝ) (P : Shape m l → Shape r l → Prop)
    (F g : Shape m l → Shape r l → ℝ) (A : ℝ → Prop),
    eps n ≤ pr (Function.uncurry P) →
    panel n ((boxBalls e W).near 1) P F → (∀ p, D r n (g p)) →
    Cost a J A → (∀ p z, P p z → A (F p z - g p z)) →
    ∃ E, Cost a (c*(J+n^4)) E ∧ eps (c*n) ≤ pr (fun x : Shape m l × Shape r l =>
      P x.1 x.2 ∧ E (F x.1 x.2))

theorem peel_none (m N : ℕ) : Peel m 0 N 1 := by
  intro n l d e a J _ _ _ _ _ _ W P F g A hp _ hg hA hfit
  rw [one_mul,one_mul]
  refine ⟨A,hA.mono le_rfl (by omega),hp.trans (pr_mono ?_)⟩
  rintro ⟨p,z⟩ hz
  have heq : z = Fin.elim0 := Subsingleton.elim _ _
  subst z
  have h := hfit p Fin.elim0 hz
  rw [D_zero.mp (hg p),sub_zero] at h
  exact ⟨hz,h⟩

#print axioms flat_capture
#print axioms peel_none
end Cyclic.Orders.Joint.Spread
end
