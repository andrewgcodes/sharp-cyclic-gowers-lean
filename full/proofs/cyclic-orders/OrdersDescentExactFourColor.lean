import OrdersDescentExactFourRound

/-! A constant number of colors per auxiliary position suffices to
separate all distinct local integer carries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Finset
set_option autoImplicit false
variable {m u q n : ℕ}

abbrev Tint := ↥(Icc (-16 : ℤ) 16)

instance : Inhabited Tint := ⟨⟨0,by simp⟩⟩

def tint (x : ℝ) : Tint :=
  if h : ⌊8*x⌋ ∈ Icc (-16:ℤ) 16 then ⟨_,h⟩ else default

lemma tint_val {x : ℝ} (hx : |x| ≤ 2) : (tint x).val = ⌊8*x⌋ := by
  rw [abs_le] at hx
  have h : ⌊8*x⌋ ∈ Icc (-16:ℤ) 16 := by
    apply mem_Icc.mpr
    exact ⟨Int.le_floor.mpr (by push_cast; linarith),Int.floor_le_floor (show 8*x ≤ 16 by linarith)
      |>.trans (by norm_num)⟩
  rw [tint,dif_pos h]

lemma tint_close {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (h : tint x = tint y) :
    |x-y| ≤ 1/8 := by
  have he := congrArg Subtype.val h
  rw [tint_val hx,tint_val hy] at he
  have h1 := Int.floor_le (8*x)
  have h2 := Int.lt_floor_add_one (8*x)
  rw [he] at h1 h2
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (8*y),Int.lt_floor_add_one (8*y)]

lemma tint_norm {x y : Vec m} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    (h : tint ∘ x = tint ∘ y) : ‖x-y‖ ≤ 1/8 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply]
  exact tint_close ((Nil.abs_coord_le _ i).trans hx) ((Nil.abs_coord_le _ i).trans hy)
    (congrFun h i)

abbrev Color (u q : ℕ) := (Fin u → Tint) × (Fin q → Tint) × (Fin q → Tint)

lemma color_size (hu : u ≤ n) (hq : q ≤ n) : Fintype.card (Color u q) ≤ 2^(18*n) := by
  have he : Fintype.card Tint ≤ 2^6 := by
    rw [Fintype.card_coe,Int.card_Icc]
    decide
  simp only [Color,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_add,← pow_add]
  refine (Nat.pow_le_pow_left he _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms color_size
end Cyclic.Orders.NearFour.Exact.Fast
end
