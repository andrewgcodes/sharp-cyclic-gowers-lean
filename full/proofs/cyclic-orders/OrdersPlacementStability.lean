import OrdersPlacementCell

/-! The error after rounding an arbitrary real row has
a uniform Lipschitz bound. Away from the original cell
boundary this fixes the integer correction exactly. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}


lemma residual_bound (R : Vec m) (hx : ∀ i, |x i| ≤ δ) :
    |residual R x| ≤ m * (δ/2) := by
  unfold residual
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (j : Fin m) : |(R j - (round (R j) : ℝ)) * x j| ≤ δ/2 := by
    rw [abs_mul]
    refine (mul_le_mul (abs_sub_round _) (hx j) (abs_nonneg _) (by norm_num)).trans_eq ?_
    ring
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => ht j)

lemma cut_variation (R : Vec m) (c : ℝ) (hx : ∀ i, |y i-x i| ≤ δ)
    (hs : |t-s| ≤ δ) :
    |cut R y c t - cut R x c s| ≤ m * (δ/2) + δ := by
  have he : cut R y c t - cut R x c s = residual R (y-x) + (t-s) := by
    simp only [cut,residual,Pi.sub_apply,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (residual_bound R hx) hs)

theorem floor_stable {a b ε : ℝ} (hh : |b-a| ≤ ε)
    (hl : ε ≤ Int.fract a) (hu : Int.fract a < 1-ε) :
    ⌊b⌋ = ⌊a⌋ := by
  rw [Int.floor_eq_iff]
  obtain ⟨hn,hp⟩ := abs_le.mp hh
  unfold Int.fract at hl hu
  constructor <;> linarith

theorem Lift.correction (h : Lift R x s) (hx : ∀ i, |y i-x i| ≤ δ)
    (hs : |t-s| ≤ δ) (hl : m*(δ/2)+δ ≤ Int.fract (row R x + c))
    (hu : Int.fract (row R x + c) < 1-(m*(δ/2)+δ)) :
    ⌊cut R y c t⌋ = ⌊cut R x c s⌋ := by
  rw [h.fraction] at hl hu
  exact floor_stable (cut_variation R c hx hs) hl hu

#print axioms residual_bound
#print axioms cut_variation
#print axioms floor_stable
#print axioms Lift.correction

end Cyclic.Orders.Joint.Placement
end
