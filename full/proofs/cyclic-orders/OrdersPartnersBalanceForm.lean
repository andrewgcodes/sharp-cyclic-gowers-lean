import OrdersDenomBalanceTruncate
import OrdersPartnersBalanceLabels

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity
namespace Horizontal

abbrev Size (G : Model d) := Trunc.dim G 2
abbrev hor (G : Model d) := Trunc.drop G 2

lemma key_one (G : Model d) (j : Fin (Size G)) : G.w (Trunc.key G 2 j) = 1 := by
  have := Trunc.key_low G 2 j
  have := G.positive (Trunc.key G 2 j)
  omega

lemma hor_mul (G : Model d) (x y : Vec d) :
    hor G (G.mul x y) = hor G x + hor G y := by
  funext i
  exact G.mul_low (G.level_one x) (G.level_one y) _ (Trunc.key_low G 2 i)

lemma hor_axis (G : Model d) (i : Fin (Size G)) (v : ℝ) :
    hor G (axis (Trunc.key G 2 i) v) = axis i v := Trunc.drop_axis G 2 i v

lemma form_cross {k : ℕ} {f : Vec d → Vec d → ℝ} (hf : Cross G.w k f)
    (hk : k ≤ 2) :
    ∃ A : LinearMap.BilinForm ℝ (Vec (Size G)), ∀ x y, A (hor G x) (hor G y) = f x y := by
  induction hf with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | pair i j =>
    obtain ⟨i,rfl⟩ := Trunc.key_surj G 2 i (by have := G.positive j; omega)
    obtain ⟨j,rfl⟩ := Trunc.key_surj G 2 j (by have := G.positive (Trunc.key G 2 i); omega)
    refine ⟨LinearMap.mk₂ ℝ (fun x y : Vec (Size G) => x i * y j) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
    · intros; simp [add_mul]
    · intros; simp [mul_assoc]
    · intros; simp [mul_add]
    · intros; simp [mul_left_comm]
  | @left n f i h _ | @right n f i h _ =>
    refine ⟨0,fun x y => ?_⟩
    dsimp only
    rw [G.cross_vanish h (G.level_one x) (G.level_one y) (by have := G.positive i; omega),mul_zero]
    rfl
  | scale c _ ih =>
    obtain ⟨A,ha⟩ := ih hk
    exact ⟨(c:ℝ) • A,fun _ _ => by rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,ha]⟩
  | add _ _ ih jh =>
    obtain ⟨A,ha⟩ := ih hk
    obtain ⟨B,hb⟩ := jh hk
    exact ⟨A+B,fun _ _ => by rw [LinearMap.add_apply,LinearMap.add_apply,ha,hb]⟩
  | mono h _ ih => exact ih (h.trans hk)

def Correct (G : Model d) (l : Z d) (A : LinearMap.BilinForm ℝ (Vec (Size G))) : Prop :=
  ∀ x y, A (hor G x) (hor G y) =
    pairing l (G.mul x y) - (pairing l x + pairing l y)

theorem correction_exists {l : Z d} (hl : ∀ i, G.w i ≠ 2 → l i = 0) :
    ∃ A, Correct G l A := by
  have he (i : Fin d) : ∃ A : LinearMap.BilinForm ℝ (Vec (Size G)), ∀ x y,
      A (hor G x) (hor G y) =
        (l i:ℝ) * (G.mul x y i - (x i + y i)) := by
    by_cases hi : G.w i = 2
    · obtain ⟨A,ha⟩ := form_cross (G.law i) hi.le
      exact ⟨(l i:ℝ) • A,fun x y => by rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,ha]⟩
    exact ⟨0,fun _ _ => by simp [hl i hi]⟩
  choose A ha using he
  refine ⟨∑ i, A i,fun x y => ?_⟩
  simp only [LinearMap.sum_apply,ha,pairing,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib]

variable {l : Z d} {A : LinearMap.BilinForm ℝ (Vec (Size G))}

lemma Correct.integral_form (h : Correct G l A) (x y : Vec (Size G)) (hx : integral x) (hy : integral y) :
    ∃ k : ℤ, A x y = k := by
  have hx' := Trunc.pad_integral G 2 hx
  have hy' := Trunc.pad_integral G 2 hy
  have he := h (Trunc.pad G 2 x) (Trunc.pad G 2 y)
  rw [hor,Trunc.drop_pad,Trunc.drop_pad] at he
  obtain ⟨j,hj⟩ := pairing_whole l hx'
  obtain ⟨k,hk⟩ := pairing_whole l hy'
  obtain ⟨m,hm⟩ := pairing_whole l (G.mul_integral hx' hy')
  exact ⟨m-(j+k),by rw [he,hj,hk,hm,Int.cast_sub,Int.cast_add]⟩

lemma Correct.bracket (h : Correct G l A) (x y : Vec d) :
    pairing l (G.comm x y) = A (hor G x) (hor G y) - A (hor G y) (hor G x) := by
  have hz : hor G (G.comm x y) = 0 := funext fun i =>
    G.level_comm (G.level_one x) (G.level_one y) _ (Trunc.key_low G 2 i)
  have he := h (G.comm x y) (G.mul y x)
  have hmul : G.mul (G.comm x y) (G.mul y x) = G.mul x y := by
    rw [Model.comm,G.inv_mul_cancel_right]
  rw [hz,map_zero,LinearMap.zero_apply,hmul] at he
  rw [h,h]
  linarith

#print axioms correction_exists
#print axioms Correct.bracket
end Horizontal
end Rarity

end Cyclic.Orders.Nil.Balance
end
