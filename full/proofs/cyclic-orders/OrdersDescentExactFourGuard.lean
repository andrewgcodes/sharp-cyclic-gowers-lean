import OrdersDescentExactFourDefs
import OrdersUnitsNearFourAffine

/-! A consistent set of short lifts extends to a guarded real section.
The cutoff is an upper envelope of cones around the prescribed real
values. This requires no regularity off the selected set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Guard
open Nil (integral integral_zero)
open scoped Classical
set_option autoImplicit false
variable {p d : ℕ} {ρ C : ℝ}

lemma iadd {a b : Vec d} (ha : integral a) (hb : integral b) : integral (a+b) := by
  convert ha.sub (integral_zero.sub hb) using 1
  abel

lemma ineg {a : Vec d} (ha : integral a) : integral (-a) := by
  simpa using integral_zero.sub ha

lemma affine {f g : ZMod p → Vec d} (h : AffineLift f)
    (hi : ∀ x, integral (g x - f x)) : AffineLift g := by
  intro x y
  convert iadd (h x y) ((iadd (hi x) (hi y)).sub (hi (x+y))) using 1
  abel

def wrap (x : Vec d) : Vec d := fun i => x i - round (x i)

lemma wrap_bound (x : Vec d) : ‖wrap x‖ ≤ 1/2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_sub_round _

lemma wrap_int (x : Vec d) : integral (wrap x - x) := by
  intro i
  exact ⟨-round (x i),by rw [Pi.sub_apply,wrap,Int.cast_neg]; ring⟩

/-- Compatibility is needed only between prescribed centers in one class. -/
def Compatible (S : Set (Vec d)) (ρ : ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ z : Vec d, integral (b-a-z) → ‖z‖ ≤ 10*ρ → b-a=z

def Close (S : Set (Vec d)) (ρ : ℝ) (x : Vec d) : Prop :=
  ∃ a ∈ S, ‖x-a‖ ≤ ρ

def scores (S : Set (Vec d)) (C : ℝ) (x : Vec d) : Set ℝ :=
  {r | r = 0 ∨ ∃ a ∈ S, r = min 1 (2 - C*‖x-a‖)}

def taper (S : Set (Vec d)) (C : ℝ) (x : Vec d) := sSup (scores S C x)

variable {S : Set (Vec d)}

lemma scores_bdd (S : Set (Vec d)) (C : ℝ) (x : Vec d) : BddAbove (scores S C x) := by
  refine ⟨1,?_⟩
  rintro _ (rfl|⟨_,_,rfl⟩)
  · exact zero_le_one
  exact min_le_left _ _

lemma taper_ge (S : Set (Vec d)) (C : ℝ) (x : Vec d) : 0 ≤ taper S C x :=
  le_csSup (scores_bdd _ _ _) (Or.inl rfl)

lemma taper_le (S : Set (Vec d)) (C : ℝ) (x : Vec d) : taper S C x ≤ 1 := by
  apply csSup_le (show (scores S C x).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨_,_,rfl⟩)
  · exact zero_le_one
  exact min_le_left _ _

lemma taper_at {x a : Vec d} (ha : a ∈ S) (hx : C*‖x-a‖ ≤ 1) :
    taper S C x = 1 := by
  refine le_antisymm (taper_le _ _ _) (le_csSup (scores_bdd _ _ _) ?_)
  exact Or.inr ⟨a,ha,(min_eq_left (by linarith : 1 ≤ 2 - C*‖x-a‖)).symm⟩

lemma taper_close (hC : 0 < C) {x : Vec d} (ht : 0 < taper S C x) :
    Close S (2*C⁻¹) x := by
  by_contra! hh
  apply ht.not_ge
  apply csSup_le (show (scores S C x).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨a,ha,rfl⟩)
  · exact le_rfl
  have he : 2*C⁻¹ < ‖x-a‖ := lt_of_not_ge fun h => hh ⟨_,ha,h⟩
  rw [← div_eq_mul_inv,div_lt_iff₀ hC] at he
  exact (min_le_right _ _).trans (by nlinarith)

lemma taper_move (hC : 0 ≤ C) (x y : Vec d) :
    taper S C x ≤ taper S C y + C*‖y-x‖ := by
  apply csSup_le (show (scores S C x).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨a,ha,rfl⟩)
  · exact add_nonneg (taper_ge _ _ _) (by positivity)
  have hl : min 1 (2-C*‖y-a‖) ≤ taper S C y :=
    le_csSup (scores_bdd _ _ _) (Or.inr ⟨_,ha,rfl⟩)
  have ht : ‖y-a‖ ≤ ‖y-x‖ + ‖x-a‖ := by simpa using norm_add_le (y-x) (x-a)
  have h := mul_le_mul_of_nonneg_left ht hC
  refine le_trans ?_ (add_le_add_left hl _)
  rw [← min_add_add_right]
  exact le_min ((min_le_left _ _).trans (by nlinarith [norm_nonneg (y-x)]))
    ((min_le_right _ _).trans (by linarith))

end Cyclic.Orders.NearFour.Exact.Guard
end
