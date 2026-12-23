import OrdersArrayLiftModelProfile

/-! Account for both the translation and evaluation costs
at a single site. Passing to the chain metric also costs
at most the dimension of the coefficient model. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}
open Finsupp (degree)


def siteRate (k A : ℕ) := (A+(k-1)+boxRate k A+1)*k+k

def chainRate (k A : ℕ) := siteRate k A + (layerCost k A + (k-1))

theorem bound_siteCost (hn : 1 ≤ n) (hm : m ≤ A*n) (hd : d ≤ A*n^(k-1)) :
    DyadicBound n (siteRate k A) (siteCost d m k ((2:ℝ)^n)) := by
  have hu : DyadicBound n 0 1 := by simp [DyadicBound]
  have hv : DyadicBound n 1 ((2:ℝ)^n) := ⟨by positivity,by rw [one_mul]⟩
  have ht := (DyadicBound.natural hn hd).mul (bound_boxCost hn hm k)
  have hh := ((hu.add ht hn).pow k).mul (hv.pow k)
  rw [zero_add,one_mul] at hh
  exact hh

theorem bound_chainCost (h : profile G.w G.step A n) (hk : 1 ≤ G.step)
    (hn : 1 ≤ n) (hm : m ≤ A*n) :
    DyadicBound n (chainRate G.step A) (siteCost d m G.step ((2:ℝ)^n) * dim G m) :=
  (bound_siteCost hn hm (h.size hk)).mul
    (DyadicBound.natural hn (dim_bound G m h hn hm hk))

#print axioms bound_siteCost
#print axioms bound_chainCost

end Cyclic.Orders.Joint.ArrayLift
end
