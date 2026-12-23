import OrdersDriftUnique
import OrdersRectNearFourCD

/-! Equality of the original reading on a dense common support
forces equality of the two global homomorphisms. The numerical
labels used elsewhere need not have any common support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
variable {p k : ℕ} [Fact (Nat.Prime p)]

theorem uniform_small {S : ZMod p → Prop} (hs : eps k ≤ pr S) (hp : 2^(k+1) ≤ p)
    (P : ZMod p →+ Space U W)
    (h : ∀ a b, S a → S b → Close (step U W) D (P (a-b))) (x : ZMod p) :
    Close (step U W) ((2:ℝ)^(k+1)*D) (P x) := by
  let E := fun (n : ℕ) (z : ZMod p) => Close (step U W) ((n:ℝ)*D) (P z)
  have hz : E 0 0 := ⟨0,by simp,by simp⟩
  have ha (n x y z) (he : E n x) (hy : S y) (hz : S z) : E (n+1) (x+(y-z)) := by
    unfold E
    rw [map_add,Nat.cast_succ,add_mul,one_mul]
    exact Close.add he (h y z hy hz)
  have hh := NearFour.Three.cover_induction S hs hp E hz ha x
  simpa only [E,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem common_support (hg : Gap U W R) (hR : 3*((2:ℝ)^(k+1)*(D+D)) ≤ R)
    {S : ZMod p → Prop} (hs : eps k ≤ pr S) (hp : 2^(k+1) ≤ p)
    (g : ZMod p → ZMod p → Space U W) (P Q : ZMod p →+ Space U W)
    (hu : ∀ x y, S x → S y → Close (step U W) D (g x y-P (x-y)))
    (hv : ∀ x y, S x → S y → Close (step U W) D (g x y-Q (x-y))) :
    P = Q := by
  apply sub_eq_zero.mp
  apply vanishes hg hR
  apply uniform_small hs hp
  intro x y hx hy
  have h := (hv x y hx hy).add (hu x y hx hy).neg
  rw [show g x y-Q (x-y) + -(g x y-P (x-y)) = P (x-y)-Q (x-y) by abel] at h
  exact h

#print axioms common_support
end Cyclic.Orders.Joint.Drift
end
