import OrdersSpreadSums

/-! The arity zero case and the cost of a single
additional scalar. -/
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



abbrev Cycle (l : ℕ) := ZMod (2*2^l)
abbrev Shape (m l : ℕ) := Steps m (Cycle l)

theorem singleton (x : ℝ) (hn : 1 ≤ n) : Cost n (3*n^4) (fun y => y = x) := by
  refine ⟨(range (2^(2*n)+1)).image (fun i : ℕ => i • x),card_image_le.trans ?_,?_⟩
  · rw [card_range]
    have hh : n ≤ n^4 := Nat.le_self_pow (by decide) _
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*n+1 ≤ 3*n^4 by omega))
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=2*n)
    omega
  rintro y ⟨r,P,z,hP,hz,rfl⟩
  refine mem_image.mpr ⟨∑ i, z i,mem_range.mpr (by omega),?_⟩
  simp only [hP,Finset.sum_smul]

def Captures (m N c : ℕ) :=
  ∀ {n l d e : ℕ}, N ≤ n → 2 ≤ n → l ≤ n^2 → d ≤ n^3 → e ≤ n →
  ∀ (W : Fin d → ℝ) (P : Shape m l → Prop) (f : Shape m l → ℝ),
    eps n ≤ pr P → lines n ((boxBalls e W).near 1) P f →
    ∃ A, Cost n (c*n^4) A ∧ eps (c*n) ≤ pr (fun x => P x ∧ A (f x))

theorem zero (N : ℕ) : Captures 0 N 3 := by
  intro n l d e _ hn _ _ _ W P f hp _
  refine ⟨_,singleton (f Fin.elim0) (by omega),?_⟩
  apply (eps_le (by omega : n ≤ 3*n)).trans
  exact hp.trans (pr_mono fun x hx => ⟨hx,congrArg f (Subsingleton.elim x Fin.elim0)⟩)

#print axioms zero
end Cyclic.Orders.Joint.Spread
end
