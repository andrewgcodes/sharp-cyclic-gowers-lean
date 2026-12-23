import OrdersLayersQuantCollect

/-! A uniform bound for the two finite correction algorithms.
There is one update per weight, independent of the dimension. -/
noncomputable section
namespace Cyclic.Orders.Nil
open LineBound
set_option autoImplicit false
variable {d k a q : ℕ} {M : ℝ}

namespace LineBound

def loop (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 + max (loop k a n) (1+a+loop k a n*k)

theorem loop_bound (hm : 2 ≤ M) (p : ℕ → Vec d) (h0 : p 0 = 0)
    (h : ∀ n q : ℕ, ‖p n‖ ≤ M^q → ‖p (n+1)‖ ≤ M^q + (1 + M^(1+a+q*k)))
    (n : ℕ) : ‖p n‖ ≤ M^(loop k a n) := by
  have hm' : 1 ≤ M := by linarith
  induction n with
  | zero => simp [h0,loop]
  | succ n ih =>
    let q := loop k a n
    let e := max q (1+a+q*k)
    have hq : M^q ≤ M^e := pow_le_pow_right₀ hm' (le_max_left _ _)
    have hk : M^(1+a+q*k) ≤ M^e := pow_le_pow_right₀ hm' (le_max_right _ _)
    have he : 1 ≤ M^e := one_le_pow₀ hm'
    have h3 : (3:ℝ) ≤ M^2 := by nlinarith
    rw [loop,pow_add]
    refine (h n q ih).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans he)))
    linarith only [hq,hk,he]

def dec (k : ℕ) := loop k (enc k k) k
def product (k : ℕ) := 1+dec k+(1+1+enc k k*k)*k
def inverse (k : ℕ) := loop k (product k) k

end LineBound

namespace Raw
variable (R : Raw d)

lemma decode_ball (hs : R.step = k) (hm : 2 ≤ M) (hc : cost k ≤ M)
    (he : Ball R.encode (M^(enc k k))) : Ball R.decode (M^(dec k)) := by
  intro z hz
  have hm' : 1 ≤ M := by linarith
  rw [decode,hs]
  refine loop_bound hm (R.iterate z) rfl ?_ k
  intro n q ih
  rw [iterate]
  exact (norm_add_le _ _).trans (add_le_add ih
    ((norm_sub_le _ _).trans (add_le_add hz ((R.encode_poly hs).at_power hm' hc he ih))))

lemma op_ball (hs : R.step = k) (hm : 2 ≤ M) (hc : cost k ≤ M)
    (hb : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ M)
    (he : Ball R.encode (M^(enc k k))) (hd : Ball R.decode (M^(dec k))) :
    Ball (fun z : Vec d × Vec d => R.model.mul z.1 z.2) (M^(product k)) := by
  have hm' : 1 ≤ M := by linarith
  have hball : Ball (fun z : Vec d × Vec d => R.mul z.1 z.2) (M^1) := by
    intro z hz
    rw [Prod.norm_def,max_le_iff] at hz
    rw [pow_one]
    exact hb _ _ hz.1 hz.2
  intro z hz
  rw [Prod.norm_def,max_le_iff] at hz
  have hpair : ‖(R.encode z.1,R.encode z.2)‖ ≤ M^(enc k k) := by
    rw [Prod.norm_def]
    exact max_le (he _ hz.1) (he _ hz.2)
  exact (R.decode_poly hs).at_power hm' hc hd ((R.mul_poly hs).at_power hm' hc hball hpair)

lemma inv_ball (hs : R.step = k) (hm : 2 ≤ M) (hc : cost k ≤ M)
    (ho : Ball (fun z : Vec d × Vec d => R.model.mul z.1 z.2) (M^(product k))) :
    Ball R.model.inv (M^(inverse k)) := by
  intro z hz
  have hm' : 1 ≤ M := by linarith
  rw [Model.inv,model_step,hs]
  refine loop_bound hm (R.model.solve z) rfl ?_ k
  intro n q ih
  have hpair : ‖(z,R.model.solve z n)‖ ≤ M^q := by
    rw [Prod.norm_def]
    exact max_le (hz.trans (one_le_pow₀ hm')) ih
  rw [Model.solve]
  refine (norm_sub_le _ _).trans (add_le_add ih ?_)
  exact ((R.op_poly hs).at_power hm' hc ho hpair).trans (le_add_of_nonneg_left zero_le_one)

#print axioms decode_ball
#print axioms op_ball
#print axioms inv_ball
end Raw
end Cyclic.Orders.Nil
end
