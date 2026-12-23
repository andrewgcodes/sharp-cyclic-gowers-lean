import OrdersPlacementRead

/-! Separate numerical from moving arguments. Numerical
inputs at the same site are identical even on a boundary.
Moving inputs need a margin only at the starting point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}
variable {W : Fin n → Vec m} {v : Vec n}


def Margin (W : Fin n → Vec m) (v : Vec n) (x : Vec m) (δ : ℝ) : Prop :=
  ∀ i, m*(δ/2)+δ ≤ Int.fract (row (W i) x + v i) ∧
    Int.fract (row (W i) x + v i) < 1-(m*(δ/2)+δ)

def Guard (W : Fin n → Vec m) (v : Vec n) (x y : Vec m) (δ : ℝ) : Prop :=
  y = x ∨ ((∀ i, |y i-x i| ≤ δ) ∧
    (∀ i, |clock (W i) y - clock (W i) x| ≤ δ) ∧ Margin W v x δ)

theorem Guard.adjust_eq (h : Guard W v x y δ) (i : Fin n) :
    adjust (W i) y (v i) = adjust (W i) x (v i) := by
  rcases h with rfl|⟨hx,hs,hm⟩
  · rfl
  exact (clock_lift (W i) x).correction hx (hs i) (hm i).1 (hm i).2

theorem Guard.close (h : Guard W v x y δ) (hδ : 0 ≤ δ) :
    ∀ i, |stack W v y i - stack W v x i| ≤ δ := by
  have he := h.adjust_eq
  rcases h with rfl|⟨hx,hs,_⟩
  · simpa only [sub_self,abs_zero] using fun _ : Fin (m+(n+n)) => hδ
  intro i
  unfold stack
  cases i using Fin.addCases with
  | left a => simpa only [Fin.append_left] using hx a
  | right a =>
    simp only [Fin.append_right]
    cases a using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hs j
    | right j =>
      simp only [Fin.append_right,he,sub_self,abs_zero]
      exact hδ

#print axioms Guard.adjust_eq
#print axioms Guard.close

end Cyclic.Orders.Joint.Placement
end
