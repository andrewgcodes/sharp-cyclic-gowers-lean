import OrdersRebaseGuard

/-! The same bounded pair can be evaluated on a new
parameter set. Changing the clocks then multiplies the
common amplitude by the taper, retaining the two bounds. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (PairGuard CubicForm QuadraticForm)
open Gowers
variable {I J : Type} {X : I → Vec r} {Y : I → Vec s} {w : I → ℂ}


structure Common (B : ℝ) (X : I → Vec r) (Y : I → Vec s) (w : I → ℂ) : Prop where
  one : 1 ≤ B
  first : ∀ i, ‖X i‖ ≤ B
  second : ∀ i, ‖Y i‖ ≤ B
  stable : ∀ i j, PairGuard B (X i) (X j) (Y i) (Y j) (w i) (w j)

theorem Common.comp (h : Common B X Y w) (f : J → I) :
    Common B (X ∘ f) (Y ∘ f) (w ∘ f) :=
  ⟨h.one,fun j => h.first (f j),fun j => h.second (f j),fun i j => h.stable (f i) (f j)⟩

def raised (R : Fin r → Vec b) (a : Vec r) (c : Vec b) (X : I → Vec r) (Z : I → Vec b) :=
  fun i => augment R a c (X i) (Z i)

def tapered (θ : I → ℝ) (w : I → ℂ) := fun i => (θ i:ℂ) * w i

theorem Common.raise (h : Common B X Y w) (hb : b ≤ 2)
    {Z : I → Vec b} {θ : I → ℝ} (hz : ∀ i, ‖Z i‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (ht : ∀ i j, Taper (Z i) (Z j) (θ i) (θ j))
    (R : Fin r → Vec b) (S : Fin s → Vec b) (a : Vec r) (a' : Vec s) :
    Common (32*B) (raised R a c X Z) (raised S a' c Y Z) (tapered θ w) := by
  have h₁ := h.one
  have h₂ : B + 3/2 ≤ 32*B := by linarith
  exact ⟨by linarith,fun i => (augment_norm (R:=R) (a:=a) hb h₁ (h.first i) (hz i) hc).trans h₂,
    fun i => (augment_norm (R:=S) (a:=a') hb h₁ (h.second i) (hz i) hc).trans h₂,
    fun i j => augmented_guard hb h₁ (ht i j) (h.stable i j) R S a a' c⟩

#print axioms Common.comp
#print axioms Common.raise

end Cyclic.Orders.Joint.Rebase
end
