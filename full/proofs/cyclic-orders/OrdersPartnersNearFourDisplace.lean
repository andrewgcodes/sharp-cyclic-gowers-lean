import OrdersPartnersNearFourSmooth

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

def shift (P : Law G) (y : G) := P.map (fun z => z+y)

@[simp] lemma avg_shift (P : Law G) (y : G) (f : G → ℝ) :
    (shift P y).avg f = P.avg (fun z => f (z+y)) := avg_map _ _ _

lemma avg_abs_le (p : Law ω) (f : ω → ℝ) : |p.avg f| ≤ p.avg (fun x => |f x|) := by
  unfold Law.avg
  simpa only [abs_mul,abs_of_nonneg (p.nn _)] using
    abs_sum_le_sum_abs (fun x => p.mass x * f x) univ

def l1 (P Q : Law ω) := ∑ x, |P.mass x - Q.mass x|

lemma test_l1 (P Q : Law ω) (f : ω → ℝ) (hf : ∀ x, |f x| ≤ 3*q) :
    |P.avg f - Q.avg f| ≤ l1 P Q * (3*q) := by
  rw [Law.avg,Law.avg,← sum_sub_distrib,l1,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

lemma shift_avg (P V : Law G) :
    V.bind (shift P) = P.conv V := by
  apply avg_ext
  intro f
  rw [avg_bind,avg_conv]
  simp only [avg_shift]
  rw [avg_swap]

lemma translation (P V : Law G) :
    (V.avg (fun y => l1 (shift P y) (P.conv V)))^2 ≤ 4 * P.cost V := by
  have hv : V.avg (fun y => (shift P y).KL (P.conv V)) = P.cost V := by
    have h (y : G) : (shift P y).H = P.H :=
      H_map_inj P _ (add_left_injective _)
    simp only [Law.KL,h,avg_sub,avg_const,← avg_bind V (shift P),shift_avg]
    rfl
  rw [← hv,← avg_smul]
  apply (V.avg_sq _).trans
  apply V.avg_mono
  intro i hi
  apply pinsker
  intro x hx
  rw [← shift_avg]
  exact (V.bind_support _ _).mpr ⟨i,hi,hx⟩

lemma square_cost (V R : Law G) (r : ℕ) :
    ((convPow (V.dif V) r).conv R).cost V * ((r:ℝ)+1) ≤ Real.log (Fintype.card G) := by
  rw [Law.dif,convPow_conv,Law.conv_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (Law.diminish _ _ _) (by positivity)) ?_
  exact (convPow_cost _ _).trans (Law.H_card _)

lemma displaced_l1 (V R : Law G) (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q)
    (hr : q^8 ≤ r) :
    let P := (convPow (V.dif V) r).conv R
    V.avg (fun y => l1 (shift P y) (P.conv V)) * (3*q) ≤ 1/(2*q) := by
  intro P
  let b := V.avg (fun y => l1 (shift P y) (P.conv V))
  have h := (square_cost V R r).trans hg
  have h' : b^2 * q^8 ≤ 4 * q := by
    have h₁ := mul_le_mul_of_nonneg_left
      (hr.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_right (translation P V) (by positivity : 0 ≤ (r:ℝ)+1)
    exact (h₁.trans h₂).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  change b * (3*q) * (2*q) ≤ 1
  have h₃ : (b * (3*q) * (2*q))^2 * q^4 ≤ 144*q := by nlinarith only [h']
  have h₄ : 144*q ≤ q^4 := by
    rw [pow_succ q 3]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (144:ℝ) ≤ 16^3).trans
      (pow_le_pow_left₀ (by norm_num) hq _)) (by linarith)
  have h₅ := (mul_le_mul_iff_of_pos_right (by positivity : 0 < q^4)).mp
    ((h₃.trans h₄).trans_eq (one_mul _).symm)
  nlinarith only [h₅,sq_nonneg (b * (3*q) * (2*q) - 1)]

/-- The shift carried by the second marginal is arbitrary. Averaging
over two independent translates of the half-step law removes it. -/
lemma mix_shift (V R : Law G) (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q)
    (hr : q^8 ≤ r) (f : G → G → ℝ) (hf : ∀ x y, |f x y| ≤ 3*q) :
    let P := (convPow (V.dif V) r).conv R
    |(V.dif V).avg (fun x => P.avg fun s => f x (s-x)) -
      (V.dif V).avg (fun x => P.avg fun s => f x s)| ≤ 1/q := by
  intro P
  have hd := displaced_l1 V R hq hg hr
  let b := fun y => l1 (shift P y) (P.conv V) * (3*q)
  have hb : V.avg b ≤ 1/(2*q) := by unfold b; rw [avg_mul]; exact hd
  have hh (x y : G) :
      |P.avg (fun s => f (x-y) (s-(x-y))) - P.avg (fun s => f (x-y) s)| ≤ b y + b x := by
    let g := fun s => f (x-y) (s-x)
    have hgf (s) : |g s| ≤ 3*q := hf _ _
    have hy := test_l1 (shift P y) (P.conv V) g hgf
    have hx := test_l1 (shift P x) (P.conv V) g hgf
    rw [avg_shift] at hy hx
    simp only [g,add_sub_cancel_right,show ∀ s, s+y-x = s-(x-y) by intro s; abel] at hx hy
    unfold b
    exact (abs_sub_le _ ((P.conv V).avg g) _).trans
      (add_le_add hy ((abs_sub_comm _ _).le.trans hx))
  rw [avg_dif,avg_dif,← avg_sub]
  refine (avg_abs_le _ _).trans ?_
  have h : V.avg (fun x => V.avg (fun y => b y + b x)) ≤ 1/q := by
    simp only [avg_add,avg_const]
    linarith only [hb,show 1/q = 1/(2*q)+1/(2*q) by ring]
  apply le_trans _ h
  apply V.avg_mono
  intro x _
  rw [← avg_sub]
  exact (avg_abs_le _ _).trans (V.avg_mono fun y _ => hh x y)

#print axioms mix_shift

end Cyclic.Orders.NearFour.Kernel
end
