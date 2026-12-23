import OrdersArrayLiftDyadic

/-! A linear number of axes gives an exponential bound
with exponent linear in n for the correcting translation.
The same estimate allows any fixed power in the dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {B r : ℕ} {x y : ℝ}


lemma DyadicBound.natural (hn : 1 ≤ n) (hr : r ≤ A*n^k) :
    DyadicBound n (A+k) r := by
  have h := (DyadicBound.constant hn A).mul ((DyadicBound.scale n).pow k)
  rw [one_mul] at h
  exact ⟨by positivity,le_trans (by exact_mod_cast hr : (r:ℝ) ≤ A*(n:ℝ)^k) h.2⟩

def boxRate (k A : ℕ) := (k+1) + (A+1+k+1)*k + k

theorem bound_boxCost (hn : 1 ≤ n) (hm : m ≤ A*n) (k : ℕ) :
    DyadicBound n (boxRate k A) (boxCost m k ((2:ℝ)^n)) := by
  have hm' := DyadicBound.natural (k:=1) (A:=A) (r:=m) hn (by simpa using hm)
  have ht := hm'.add (DyadicBound.constant hn k) hn
  have hk : DyadicBound n 1 ((2:ℝ)^n) := ⟨by positivity,by rw [one_mul]⟩
  have hh := ((DyadicBound.constant hn (k+1)).mul (ht.pow k)).mul (hk.pow k)
  rw [one_mul] at hh
  unfold boxCost boxRate
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add m k]
  exact hh

#print axioms DyadicBound.natural
#print axioms bound_boxCost

end Cyclic.Orders.Joint.ArrayLift
end
