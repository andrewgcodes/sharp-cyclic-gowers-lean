import OrdersTripletCloseThree

/-! Use the complete ordered three-variable expansion
at the prescribed scale. The application charges only the
number of words on the resulting common list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Supply
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}
open Cyclic.Orders.Joint.Spread (Cycle Shape Cost Captures strip pay charge)
variable {t L D : ℕ}

section
def Fits (b N c : ℕ) :=
  ∀ {n t l d e : ℕ}, N ≤ t → 2 ≤ t → t ≤ n → n ≤ t^b → l ≤ n^2 → d*t ≤ n^3 → e ≤ n →
  ∀ (W : Fin d → ℝ) (F : Shape 3 l → ℝ), chain (boxBalls e W) 3 n F →
    ∃ (g : Shape 3 l → ℝ) (A : ℝ → Prop),
      Ordered.D 3 (c*n) g ∧ Cost n (c*n^4) A ∧ ∀ x, A (F x - g x)

theorem fits (b : ℕ) (hb : 1 ≤ b) : ∃ N c : ℕ, 1 ≤ c ∧ Fits b N c := by
  obtain ⟨L,N,hL,h⟩ := Triplet.three b 1 hb le_rfl
  let c := L+(4+L)*L+1
  refine ⟨N,c,by unfold c;omega,?_⟩
  intro n t l d e hN ht ht' hn hl hd he W F hf
  have hp : 2*2^l ≤ (2:ℕ)^(n^2+1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨g,r,Y,hg,hr,hy⟩ := h (hN.trans ht') ht ht' hn (by rw [one_mul];exact hd) he hp hf
  have hcost : (2*n+L*n+2)*r ≤ c*n^4 := by
    have h₁ : 2*n+L*n+2 ≤ (4+L)*n := by rw [add_mul];omega
    apply (Nat.mul_le_mul h₁ hr).trans
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (n^4)
      (show (4+L)*L ≤ c by unfold c;omega))
  exact ⟨g,IBox (L*n) Y,hg.mono (Nat.mul_le_mul_right n (by unfold c;omega)),
    (Walks.count n (L*n) Y).mono le_rfl hcost,hy⟩

#print axioms fits
end

/-! Remove the ordered error from a partial table.
The extra exponent of t accounts for the fixed constant of
the total extension. -/
section
def Selected (L N c : ℕ) :=
  ∀ {n t l d e : ℕ}, N ≤ t → 2 ≤ t → t ≤ n → n ≤ t^L →
    l ≤ n^2 → d*t ≤ n^3 → e ≤ n →
  ∀ (W : Fin d → ℝ) (P : Shape 3 l → Prop) (f : Shape 3 l → ℝ),
    eps n ≤ pr P → lines n ((boxBalls e W).near 1) P f →
    ∃ A, Cost n (c*n^4) A ∧ eps (c*n) ≤ pr (fun x => P x ∧ A (f x))

set_option maxHeartbeats 2600000 in
theorem select (L : ℕ) (h : Captures 2 N C) (hc : 1 ≤ c) (hc' : Fits (L+1) N c) :
    ∃ M R, 1 ≤ R ∧ Selected L M R := by
  obtain ⟨a,_,ha⟩ := strip h
  obtain ⟨b,hb,hb'⟩ := Coefficients.fit 3
  refine ⟨max N b,pay a b c,by unfold pay;omega,?_⟩
  intro n t l d e hM ht ht' hn' hl hd' he W P F hP hF
  have hN := (le_of_max_le_left hM).trans ht'
  have hn := ht.trans ht'
  have hd := (Nat.le_mul_of_pos_right d (by omega : 0 < t)).trans hd'
  have hu : b*n ≤ t^(L+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (le_of_max_le_right hM) hn'
  obtain ⟨G,hG,hμ,_⟩ := hb' hn (boxBalls e W) P F (Cube.values F) hP hF
    (fun x _ => Cube.value_mem F x)
  have h₁ : n ≤ b*n := Nat.le_mul_of_pos_left n hb
  have h₂ : b*n ≤ c*(b*n) := Nat.le_mul_of_pos_left _ hc
  have h₃ := h₁.trans h₂
  obtain ⟨g,A,hg,hA,hfit⟩ := hc' (le_of_max_le_left hM) ht (ht'.trans h₁) hu
    (hl.trans (Nat.pow_le_pow_left h₁ _)) (hd'.trans (Nat.pow_le_pow_left h₁ _))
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

#print axioms select
end

/-! The remaining two face removals use the already
established two-variable and one-variable bounds. They do not
increase the required rank of the original errors. -/
section
theorem three (L : ℕ) : ∃ N C : ℕ, 1 ≤ C ∧ Selected L N C := by
  obtain ⟨N,c,hc,hw⟩ := fits (L+1) (by omega)
  obtain ⟨M,d,hd,hpair⟩ := ReturnTwo.compact_two
  let T := max N M
  have h : Fits (L+1) T c := by
    intro n t l d e ht
    exact hw ((le_max_left _ _).trans ht)
  obtain ⟨_,_,one⟩ := Spread.step (Spread.zero T)
    (show 1 ≤ Walks.bill by unfold Walks.bill;omega) (Walks.compact_one T)
  obtain ⟨_,_,two⟩ := Spread.step one hd (ReturnTwo.monotone hpair (le_max_right _ _))
  exact select L two hc h

#print axioms three
end

end Cyclic.Orders.Joint.Supply
end
