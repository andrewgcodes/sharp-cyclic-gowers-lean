import OrdersPlacementClocks

/-! Read the grid indices as linear functions of the
bounded clocks. Compose with a fixed affine retraction
before evaluating any later polynomial. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}
variable {W : Fin n → Vec m} {v : Vec n}


def indices (W : Fin n → Vec m) (v : Vec n) (x : Vec m) : Vec n :=
  fun i => (⌊row (W i) x + v i⌋ : ℝ)

def decode (W : Fin n → Vec m) : Vec (m+(n+n)) →ₗ[ℝ] Vec n :=
  LinearMap.pi fun i =>
    (∑ j : Fin m, (round (W i j) : ℝ) • LinearMap.proj (Fin.castAdd (n+n) j)) -
      LinearMap.proj (Fin.natAdd m (Fin.castAdd n i)) +
      LinearMap.proj (Fin.natAdd m (Fin.natAdd n i))

theorem decode_stack (W : Fin n → Vec m) (v : Vec n) (x : Vec m) :
    decode W (stack W v x) = indices W v x := by
  funext i
  simp only [decode,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,stack,
    Fin.append_left,Fin.append_right,smul_eq_mul]
  exact (grid_address (W i) x (v i)).symm

theorem substitute {r : ℕ} (W : Fin n → Vec m) (v : Vec n)
    (L : Vec n →ₗ[ℝ] Vec r) (b : Vec r) (x : Vec m) :
    L (indices W v x) + b = (L.comp (decode W)) (stack W v x) + b := by
  rw [LinearMap.comp_apply,decode_stack]

theorem stack_bound (hx : ∀ i, |x i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (W : Fin n → Vec m) :
    ∀ i, |stack W v x i| ≤ (m:ℝ)/2+3 := by
  intro i
  unfold stack
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact (hx j).trans (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  | right j =>
    rw [Fin.append_right]
    cases j using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact (clock_bound _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    | right a =>
      rw [Fin.append_right]
      exact adjust_bound _ hx (hv a)

#print axioms decode_stack
#print axioms substitute
#print axioms stack_bound

end Cyclic.Orders.Joint.Placement
end
