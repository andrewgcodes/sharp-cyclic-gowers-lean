import OrdersDescentQuantCover
import OrdersFibreDefs
import ShortSamplePartitions

/-! Partitions on a scaled quotient distance. The normalized tents have
diameter at most the requested scale. Their cardinality and individual
Lipschitz bounds depend only on the step and the input bit budget. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers.Glue Finset Nil
open Cyclic.Coord.Sampling (ratio)
set_option autoImplicit false

namespace Quant
variable {d B p k : ℕ} {ε : ℝ}

def tent (G : Model d) (R : ℝ) (B : ℕ) (c x : Vec d) : ℝ :=
  max (1 - 2 * (2:ℝ)^B * (R * G.dist x c)) 0

theorem tent_lip (G : Model d) (R : ℝ) (hR : 1 ≤ R) (B : ℕ) (c x y : Vec d) :
    |tent G R B c x - tent G R B c y| ≤ 2*2^B*(R*G.dist x y) := by
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(2:ℝ)^B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hR)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hR)
  rw [abs_le]
  have h := G.dist_triangle y x c
  rw [G.dist_symm y x] at h
  constructor <;> linarith only [h,G.dist_triangle x y c]

theorem tent_support (G : Model d) (R : ℝ) (hR : 1 ≤ R) (B : ℕ) (c x y : Vec d)
    (hx : 0 < tent G R B c x) (hy : 0 < tent G R B c y) :
    R * G.dist x y ≤ 1/2^B := by
  have ha := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
  have hb := (lt_max_iff.mp hy).resolve_right (lt_irrefl _)
  have h := G.dist_triangle x c y
  rw [G.dist_symm c y] at h
  apply (mul_le_mul_of_nonneg_left h (zero_le_one.trans hR)).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [ha,hb]

theorem partitions {r : ℕ} [NeZero p] (hB : 2 ≤ B) (hε : 1/(2:ℝ)^B ≤ ε) :
    Partitions (p := p) (k := k) (Distance (r+1) B) ε (2^(B^(r+11))) (2^(B^(r+11))) := by
  intro ρ hρ
  obtain ⟨d,hd,G,hs,hG,g,_,R,hR,hR',heq⟩ := hρ
  obtain ⟨J,c,hJ,hc⟩ := cover hB hd G hG hR hR'
  rw [hs] at hJ
  let f := fun x j => tent G R B (c j) (g x)
  let a := fun x => ∑ j, f x j
  have hn (x j) : 0 ≤ f x j := le_max_right _ _
  have hle (x j) : f x j ≤ a x := single_le_sum (fun i _ => hn x i) (mem_univ j)
  have ha (x) : 1/2 ≤ a x := by
    obtain ⟨j,hj⟩ := hc (g x)
    rw [le_div_iff₀ (by positivity)] at hj
    refine le_trans ?_ (hle x j)
    unfold f tent
    exact le_max_of_le_left (by linarith only [hj])
  have hp (x) : 0 < a x := lt_of_lt_of_le (by norm_num) (ha x)
  let W : Weights (X p k) := {
    J := J
    w := fun x j => f x j / a x
    nonneg := fun x j => div_nonneg (hn x j) (hp x).le
    total := fun x => by rw [← Finset.sum_div]; exact div_self (hp x).ne' }
  have hL := lip_bound hB hJ
  refine ⟨W,?_,?_,?_⟩
  · change (J:ℝ) ≤ _
    apply le_trans _ hL
    have hpow := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := B)
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  · intro x y j hx hy
    have hx' : 0 < f x j := (div_pos_iff_of_pos_right (hp x)).mp hx
    have hy' : 0 < f y j := (div_pos_iff_of_pos_right (hp y)).mp hy
    rw [heq]
    exact (tent_support G R hR B (c j) _ _ hx' hy').trans hε
  · intro x y j
    rw [heq]
    let r := 2*2^B*(R * G.dist (g x) (g y))
    have hf (i) : |f x i - f y i| ≤ r := tent_lip G R hR B (c i) _ _
    have hh : |a x - a y| ≤ J*r := by
      unfold a
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf i)).trans_eq ?_)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (ratio (ha x) (ha y) (hn y j) (hle y j) (hf j) hh).trans ?_
    rw [show r = 2 * 2^B * (R * G.dist (g x) (g y)) from rfl,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL (mul_nonneg (zero_le_one.trans hR) (G.dist_nonneg _ _))

end Quant

theorem cells (r : ℕ) (_hr : 1 ≤ r) : Cells r := by
  refine ⟨r+11,?_⟩
  intro p d B _ ε _ _ hB hε
  exact Quant.partitions hB hε

#print axioms Quant.partitions
#print axioms cells
end Cyclic.Orders.Fibre
end
