import OrdersSpreadPeel

/-! Only the arithmetic compression of a total ordered
chain is needed. Its statement permits an arbitrary ordered error
with the prescribed number of tags and a small remaining sumset. -/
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



def Compact (s N c : ℕ) :=
  ∀ {n l d e : ℕ}, N ≤ n → 2 ≤ n → l ≤ n^2 → d ≤ n^3 → e ≤ n →
  ∀ (W : Fin d → ℝ) (F : Shape s l → ℝ), chain (boxBalls e W) s n F →
    ∃ (g : Shape s l → ℝ) (A : ℝ → Prop),
      D s (c*n) g ∧ Cost n (c*n^4) A ∧ ∀ x, A (F x - g x)

def pay (a b c : ℕ) := a*(c*b)+a*(c*b^4+(c*b)^4)+1

lemma charge (a b c n : ℕ) :
    a*(c*(b*n)^4+(c*(b*n))^4) ≤ pay a b c*n^4 := by
  have hh : a*(c*b^4+(c*b)^4) ≤ pay a b c := by unfold pay;omega
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (n^4) hh)

set_option maxHeartbeats 2600000 in
theorem step (h : Captures s N C) (hc : 1 ≤ c) (hc' : Compact (s+1) N c) :
    ∃ R, 1 ≤ R ∧ Captures (s+1) N R := by
  obtain ⟨a,_,ha⟩ := strip h
  obtain ⟨b,hb,hb'⟩ := Coefficients.fit (s+1)
  refine ⟨pay a b c,by unfold pay;omega,?_⟩
  intro n l d e hN hn hl hd he W P F hP hF
  obtain ⟨G,hG,hμ,_⟩ := hb' hn (boxBalls e W) P F (Cube.values F) hP hF
    (fun x _ => Cube.value_mem F x)
  have h₁ : n ≤ b*n := Nat.le_mul_of_pos_left n hb
  have h₂ : b*n ≤ c*(b*n) := Nat.le_mul_of_pos_left _ hc
  have h₃ := h₁.trans h₂
  obtain ⟨g,A,hg,hA,hfit⟩ := hc' (hN.trans h₁) (hn.trans h₁)
    (hl.trans (Nat.pow_le_pow_left h₁ _)) (hd.trans (Nat.pow_le_pow_left h₁ _))
    (he.trans h₁) W G hG
  obtain ⟨E,hE,hout⟩ := ha (hN.trans h₃) (hn.trans h₃)
    (hl.trans (Nat.pow_le_pow_left h₃ _)) (hd.trans (Nat.pow_le_pow_left h₃ _))
    (he.trans h₃) h₃ W (fun x => P x ∧ G x = F x) F g A ((eps_le h₂).trans hμ)
    (hF.mono h₃ (fun _ h => h.1) (fun _ h => h)) hg (hA.mono h₁ le_rfl)
    (fun x hx => by rw [← hx.2];exact hfit x)
  refine ⟨E,hE.mono le_rfl (charge _ _ _ _),?_⟩
  rw [← mul_assoc c b,← mul_assoc a] at hout
  exact (eps_le (Nat.mul_le_mul_right n (show a*(c*b) ≤ pay a b c by unfold pay;omega))).trans
    (hout.trans (pr_mono fun _ hx => ⟨hx.1.1,hx.2⟩))

#print axioms step
end Cyclic.Orders.Joint.Spread
end
