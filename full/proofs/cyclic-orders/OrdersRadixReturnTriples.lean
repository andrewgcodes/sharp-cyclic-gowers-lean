import OrdersRadixCompanions

/-! Each retained pair brings back all of its current
completions. The density cost uses the current completion
threshold, regardless of the earlier restrictions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}


def above (E : Point (ZMod p) → Prop) (i : Fin 3) (T : Low p → Prop)
    (x : Point (ZMod p)) := E x ∧ T (pairAt i x)

theorem above_mass [NeZero p] {T : Low p → Prop}
    (ht : ∀ z, T z → densePairs E i v z) (hm : eps m ≤ pr T) :
    eps (m+v) ≤ pr (above E i T) := by
  let U : ZMod p × ZMod p → Prop := fun x => T ((pairEquiv p).symm x)
  have hu (x : ZMod p × ZMod p) (hx : U x) : supportedPairs E i v x := by
    have he := ht ((pairEquiv p).symm x) hx
    rwa [densePairs,Equiv.apply_symm_apply] at he
  have hh : eps m ≤ pr U := hm.trans_eq (Ordered.pr_bij (pairEquiv p).symm T).symm
  exact Response.onPairs.mass hu hh

theorem return_bound [NeZero p] {T : Low p → Prop} (hn : 2 ≤ n)
    (ht : ∀ z, T z → densePairs E i (a*n+1) z) (hm : eps (K*n+1) ≤ pr T) :
    eps ((K+a+1)*n) ≤ pr (above E i T) := by
  refine (Sharp.Select.eps_mono ?_).trans (above_mass ht hm)
  rw [add_mul,add_mul,one_mul]
  omega

#print axioms above_mass
#print axioms return_bound

end Cyclic.Orders.Joint.Radix
end
