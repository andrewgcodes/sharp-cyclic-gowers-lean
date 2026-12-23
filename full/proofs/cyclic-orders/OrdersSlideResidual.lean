import OrdersSlideList

/-! Recover a residual by lifts whose rank uses the
permitted growth exponent divided by the digit bits. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {N R r d : ℕ}

theorem simple (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hs : 2*k+4 ≤ s) (hq : horizon k s ≤ q)
    (hn : 2 ≤ n) (hf : F o = 0) (he : ∀ w, Tests A q w → eval F w = 0) :
    ∃ r, k*r ≤ J ∧ Listed A F n r := by
  obtain ⟨r,hr,v,L,hv,hL,hf'⟩ := recover h ho hk hs hq
  obtain ⟨c,hc⟩ := hf' F hf he
  refine ⟨r,hr,c,v,L,fun i j => (hv i j).trans ?_,hL,hc⟩
  have h₀ : eps s ≤ 1 := by simpa [eps] using eps_le (Nat.zero_le s)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
  linarith only [h₀]

theorem principal {D : ℕ} {B : Vec d} {v : I → Vec d} {L : Fin d → Z m →+ ℝ}
    (h : Gate.Realized A (fun i => D • F i) B v L q n) :
    Listed A (fun i => Gate.dot B (v i)) n d := by
  refine ⟨B,v,L,fun i j => ?_,h.2.1,fun i => ?_⟩
  · rw [← Real.norm_eq_abs];exact (norm_le_pi_norm _ _).trans (h.1 i)
  simp only [Gate.dot,Fintype.linearCombination_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

#print axioms simple
#print axioms principal
end Cyclic.Orders.Joint.Slide
end
