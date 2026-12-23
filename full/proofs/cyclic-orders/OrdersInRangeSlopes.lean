import OrdersInRangeModel

/-! Fit all directions under the measured grid hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]
variable {I X G E C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    [AddCommGroup X] [AddCommGroup G] [NormedAddCommGroup E]
    {π : E →+ G} {R δ τ : ℝ} {a : ℕ}
    {D : I → Prop} {P : I → ZMod p → Prop} {Z : ZMod p → V}
    {F : I → ZMod p → G} {W : X →+ V} {S : X → Prop}

open Rectify (Within inner base Long)
variable {J' : Type} [Fintype J'] [NormedSpace ℝ E] {L : ℝ}

theorem slopes_matched [NeZero p] (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T N : J' → ℕ) (d : ZMod p → J' → ℤ) (t : (J' → ℤ) → ZMod p)
    (w : (J' → ℤ) →+ V)
    (hg : Grid B D P Z (Within T) w t) (J : ℕ) [NeZero J]
    (hd : ∀ i, D i → 2*rate B ≤ pr (P i))
    (h : Tested π B a R τ D P Z F w)
    (ha : ∀ i, 2*N i ≤ a*inner (narrow T) i)
    (hb : ∀ i, a ≤ inner (narrow T) i)
    (hπ : Long π L) (hr : Gradient.Enough L ((B+1)^5) R) :
    ∃ A : I → (J' → ℤ) →+ G, ∀ x y, Within N (d x) → Within N (d y) →
      Z x-Z y = w (d x-d y) → pr (fun i => (D i ∧ P i x ∧ P i y) ∧
        ¬ Admissible π (order B) (radius J' B a R)
          (F i x-F i y-A i (d x-d y))) ≤ waste (Index B J) (1/(1+J*rate B)) τ := by
  obtain ⟨U⟩ := table J t hg F hd hdiv
  let v := base (H:=outer T)
  let u := base (H:=narrow T)
  have r := Rectify.central T
  have hfit (i : I) (hi : Gradient.Tests π ((B+1)^5) R (U.val i) v u) :=
    Gradient.slope hdiv (inner T) (U.val i) v u r.shift (fun z =>
      show Within (narrow T) (base z) from fun j => by
        simp only [base,Int.natAbs_natCast]
        exact Nat.le_of_lt_succ (z j).isLt) hπ hr hi
  obtain ⟨A,hA⟩ := U.model_matched h v u (fun j => r.subset _ (inside_small T j)) r.base r.pair
    (fun j => r.moved _ (inside_small T j)) hfit
  refine ⟨A,?_⟩
  intro x y hx hy he
  obtain ⟨k,l,hk,hl,he'⟩ := Gradient.split_pair h.1 N _ ha hb hx hy
  rw [he'] at he ⊢
  exact hA _ _ _ _ he (move_small T hk) (move_small T hl)
    (move_inside T hk) (move_inside T hl)

#print axioms slopes_matched
end Cyclic.Orders.Joint.Catalogue
end
