import OrdersScaleApply

/-! Pass between the coefficient vector and the homomorphism.
A single order is shared by the entire vector. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Rectify (Long Admissible Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    [Fintype J] {π : E →+ G} {R L : ℝ} {N : J → ℕ} {B : ℕ}
variable {X : Type} [AddCommGroup X]

def columns (A : (J → ℤ) →+ G) (i : J) := A (Pi.single i 1)

lemma expand (A : (J → ℤ) →+ G) (x : J → ℤ) : evaluate x (columns A) = A x := by
  have hx : ∑ i, x i • (Pi.single i 1 : J → ℤ) = x := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp [Pi.single_apply]
  change (∑ i, x i • A (Pi.single i 1)) = A x
  simp_rw [← map_zsmul]
  rw [← map_sum,hx]

omit [Fintype J] in
lemma divide (hd : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (g : J → G) (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : J → G, m • f = g := by
  choose y hy using fun i => hd (g i) m hm
  exact ⟨y,funext hy⟩

def row (A : X →+ (J → G)) (x : J → ℤ) := (evaluate x).comp A

theorem row_apply (A : X →+ (J → G)) (x : J → ℤ) (v : X) :
    row A x v = ∑ i, x i • A v i := rfl

theorem evaluate_add (x y : J → ℤ) (g : J → G) :
    evaluate (x+y) g = evaluate x g + evaluate y g := by
  simp [evaluate,add_smul,sum_add_distrib]

theorem evaluate_sub (x y : J → ℤ) (g : J → G) :
    evaluate (x-y) g = evaluate x g - evaluate y g := by
  simp [evaluate,sub_smul,sum_sub_distrib]

#print axioms expand
end Cyclic.Orders.Joint.Scale
end
