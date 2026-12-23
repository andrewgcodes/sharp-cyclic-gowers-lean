import OrdersGradientCorrection

/-! A pointwise estimate on the inner box at every good base.
The initial hypothesis is only an average over the large box.
The order bound does not involve the failure rate or the dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
variable {J : Type} [Fintype J]

def model (b : J → G) : (J → ℤ) →+ G where
  toFun := fun x => ∑ i, x i • b i
  map_zero' := by simp
  map_add' := fun x y => by simp [add_smul,Finset.sum_add_distrib]

def wide (M : ℕ) := three (M*M)
def err (M : ℕ) (R : ℝ) := triple (M*M) (twice M R)
def height (M : ℕ) := three M * (wide M)^102
def price (J : Type) [Fintype J] (M : ℕ) (R : ℝ) :=
  (((wide M)^102:ℕ):ℝ)*triple M R +
    (three M:ℝ)*((wide M:ℝ)^2*loss J ((wide M:ℝ)^100*err M R))

def Enough (L : ℝ) (M : ℕ) (R : ℝ) :=
  0 ≤ err M R ∧ (wide M:ℝ)^4*(4*err M R) ≤ L ∧ 16*((wide M:ℝ)^100*err M R) ≤ L

theorem fit_box (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T : J → ℕ) (D : (J → ℤ) → G) (v : I → J → ℤ)
    (hs : ∀ x, Within T x → Shift v x)
    (h : Long π L) (hL : Enough L M R)
    (ha : pr (fun z : I × I => ¬ Pass π M R D (v z.1) (v z.2)) ≤ 1/100) :
    ∃ A : (J → ℤ) →+ G, ∀ x, Within (inner T) x → Good π M R D v x →
      Admissible π (height M) (price J M R) (D x-A x) := by
  obtain ⟨f,hf,hf'⟩ := correct D v (Within T) hs ha
  obtain ⟨b,hb⟩ := slopes hdiv (central T) h hL.1 hL.2.1 hL.2.2 f hf
  refine ⟨model b,?_⟩
  intro x hx hx'
  have hy : Within T x := (central T).subset _ hx
  have H := (hf' x hy hx').add (hb x hx)
  rw [sub_add_sub_cancel] at H
  exact H

#print axioms fit_box
end Cyclic.Orders.Joint.Gradient
end
