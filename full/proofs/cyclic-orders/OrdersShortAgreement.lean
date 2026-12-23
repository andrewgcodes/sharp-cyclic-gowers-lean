import OrdersShortAgreementClose
import OrdersShortAgreementInduction

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

/-! Propagation for arbitrary tuples of additive observables. The
dictionary is closed before the test function or the parameters are
chosen. The prime threshold is independent of the exponent and rank. -/

open Propagate Cube

theorem propagation_all (e k : ℕ) : Propagation e k := by
  obtain ⟨a,ha,hc⟩ := close e
  obtain ⟨b,hb,hi⟩ := all_orders e k
  refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
  intro L hL
  have hl : L ≤ L^a := le_pow ha
  obtain ⟨P,hP⟩ := hi (L^a) (hL.trans hl)
  refine ⟨P,?_⟩
  intro p j inst hp H gH F hF
  obtain ⟨J,hj,hJ,ht⟩ := hc hL hF
  rw [pow_mul]
  refine ⟨J,hj,hJ.mono (le_pow hb),?_⟩
  intro X fX hX hX₀ T S hT hS U hu hd
  refine hP hp hJ.1 ht hX₀ T S (hT.trans hl) (hS.trans hl) U ?_ ?_
  · intro q
    exact (hu q).weaken le_rfl hl hj (Subset.refl _)
  · exact (eps_le hl).trans (hd.trans (pr_mono fun _ h => h.weaken le_rfl hl hj (Subset.refl _)))

theorem propagation (e k : ℕ) (_hk : 1 ≤ k) : Propagation e k := propagation_all e k

#print axioms compression
#print axioms propagation
#print axioms propagation_all

end Cyclic.Orders.Agreement
end
