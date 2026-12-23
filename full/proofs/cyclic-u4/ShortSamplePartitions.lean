import ShortSampleCover

/-! Partitions of unity for the positive averaging operators. The weights
are normalized tents on the explicit coordinate net, pulled back by the
descriptor. The bounds are independent of p. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Gowers.Glue Finset
set_option autoImplicit false

variable {J d B p k : ℕ} {ε : ℝ}

theorem ratio {x y a b r : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hy : 0 ≤ y) (hy' : y ≤ b) (hx : |x-y| ≤ r) (hh : |a-b| ≤ J*r) :
    |x/a-y/b| ≤ 2*(1+J)*r := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have h : |y/b| ≤ 1 := by rw [abs_of_nonneg (div_nonneg hy h₁.le),div_le_iff₀ h₁,one_mul]; exact hy'
  have hu : a * |x/a-y/b| ≤ r + J*r := by
    rw [← abs_of_pos h₀,← abs_mul,abs_of_pos h₀,show a*(x/a-y/b) = x-y - (a-b)*(y/b) by
      field_simp; ring]
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans hh
  linarith only [hu, mul_le_mul_of_nonneg_right ha (abs_nonneg (x/a-y/b))]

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

theorem lip_bound (hB : 2 ≤ B) (hJ : J ≤ 2^(200*B*B)) :
    2*(1+(J:ℝ))*(2*2^B) ≤ (2:ℝ)^(B^15) := by
  have h : 1+(J:ℝ) ≤ 2^(200*B*B+1) := by
    have h' : (J:ℝ) ≤ 2^(200*B*B) := by exact_mod_cast hJ
    rw [pow_succ]
    linarith only [h',one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 200*B*B)]
  calc
    _ ≤ 2 * (2:ℝ)^(200*B*B+1) * (2 * 2^B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ',← pow_succ',← pow_add,show B^15 = B^13 * B^2 by ring]
      have h₀ : 205 ≤ B^13 := (by decide : 205 ≤ 2^13).trans (Nat.pow_le_pow_left hB _)
      apply pow_le_pow_right₀ (by norm_num)
      exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ h₀)

theorem partitions [NeZero p] (hB : 2 ≤ B) (hε : 1/(2:ℝ)^B ≤ ε) :
    Partitions (p := p) (k := k) (Fibre.Distance B) ε (2^(B^15)) (2^(B^15)) := by
  intro ρ hρ
  obtain ⟨d,hd,G,hG,g,_,R,hR,hR',heq⟩ := hρ
  obtain ⟨J,c,hJ,hc⟩ := cover hB hd G hG hR hR'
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

#print axioms partitions
end Cyclic.Coord.Sampling
end
