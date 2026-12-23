import OrdersGowersBalance
import OrdersNetworkCounts
import OrdersControlReduce
import OrdersDescentQualitative
import OrdersBalanceDecision
import OrdersFiniteReduction

/-! The dimension and the correlation exponent come from the Haar
theorem. A qualitative inverse on sufficiently large primes is used
only to choose a finite collection of possible energy increments. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset MeasureTheory
open Sharp (eps)
open scoped Classical ComplexConjugate
set_option autoImplicit false

theorem direct_prime {s : ℕ} (hs : 2 ≤ s) (hw : Weak s) : Transfer.FinitePrime s := by
  obtain ⟨a,ha,H⟩ := haar_bound (s-1) (by omega)
  obtain ⟨C,hC,hscale⟩ := Regular.scale s a ha
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨hd,hη⟩ := hscale n hn
  have hδ : eps n ≤ 1 := by
    simpa [Sharp.eps] using eps_le (show 0 ≤ n from Nat.zero_le _)
  obtain ⟨ρ,T,P,hρ,hl,hB⟩ := boost hw (eps_pos n) hδ (eps_pos (C*n))
  have hG (A : Entry s) : Generic A (eps n) (eps (C*n)) ρ (C*n^C) := by
    refine generic hs A (distributed _ _) (counts distributed _ _) (eps_pos _) hl hB
      (b := eps (a*Regular.index s n)) (by linarith) ?_
    intro d G hk F hf h
    exact (H (Regular.index_ge s n) G hk F hf h).mono hd le_rfl
  exact iterate hρ (step_of_generic reduction hG)

end Cyclic.Orders.Nil.Balance
namespace Cyclic.Orders
open Nil.Balance
set_option autoImplicit false

theorem cyclic_of_qualitative {s : ℕ} (hs : 2 ≤ s) (h : Qualitative s) :
    CyclicUpper s :=
  cyclic_of_prime hs (direct_prime hs h.weak)

#print axioms Nil.Balance.direct_prime
#print axioms cyclic_of_qualitative
end Cyclic.Orders
end
