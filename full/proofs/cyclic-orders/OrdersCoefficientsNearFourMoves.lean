import OrdersCoefficientsNearFourPhase

/-! Convert the event transfer estimate for the alternating walk
into a Fourier estimate using a finite sum over thresholds. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {I G : Type} [Fintype I] [AddCommGroup G]

def mean (p : Law I) (f : I → ℂ) : ℂ := ∑ i, (p.mass i:ℂ)*f i

lemma mean_re (p : Law I) (f : I → ℂ) : (mean p f).re = p.avg (fun i => (f i).re) := by
  simp only [mean,Complex.re_sum,Complex.re_ofReal_mul,Law.avg]

lemma mean_im (p : Law I) (f : I → ℂ) : (mean p f).im = p.avg (fun i => (f i).im) := by
  simp only [mean,Complex.im_sum,Complex.im_ofReal_mul,Law.avg]

lemma norm_mean (p : Law I) (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) : ‖mean p f‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  rw [← p.total]
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nn i)]
  exact mul_le_of_le_one_right (p.nn _) (h i)

def transform (p : Law I) (X : I → G) (χ : G →+ UnitAddCircle) :=
  mean p (fun i => turn (χ (X i)))

namespace Transfer

variable {N : ℕ}

def level (x : ℝ) (i : Fin N) : Prop := (i.val:ℝ) < 4096*(1+x)

lemma quant (x : ℝ) :
    (∑ i : Fin N, if level x i then (1:ℝ) else 0) =
      (min N ⌈4096*(1+x)⌉₊ : ℕ) := by
  have he (i : Fin N) : level x i ↔ i.val < ⌈4096*(1+x)⌉₊ := Nat.lt_ceil.symm
  simp only [he,sum_boole]
  exact congrArg Nat.cast Fin.card_filter_val_lt

lemma quant_le (x : ℝ) (hx : -1 ≤ x) :
    (∑ i : Fin N, if level x i then (1:ℝ) else 0) ≤ 4096*(1+x)+1 := by
  rw [quant]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by linarith)).le

lemma le_quant (hN : (N:ℝ) = 8192) (x : ℝ) (_hx : -1 ≤ x) (hx' : x ≤ 1) :
    4096*(1+x) ≤ ∑ i : Fin N, if level x i then (1:ℝ) else 0 := by
  rw [quant,Nat.cast_min,hN]
  exact le_min (by linarith) (Nat.le_ceil _)

variable {p : Law I} {X : I → G} {B : Balls G} {v : G} {t : ℕ}

lemma one_aux (hN : (N:ℝ) = 8192) (hm : B.moves p X v t (1/1000000)) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (h : ∀ a b, B.near t (a-b) → |f a-f b| ≤ 1/1000) :
    p.avg (fun i => f (X i+v)) ≤ p.avg (fun i => f (X i)) + 1/500 := by
  let A := fun (j : Fin N) x => level (f (x+v)) j
  let D := fun (j : Fin N) x => level (f x + 1/1000) j
  have hq (j) : p.probability (A j ∘ X) ≤ p.probability (D j ∘ X)+1/1000000 := by
    apply hm
    intro x y hx hy
    unfold A level at hx
    unfold D level
    linarith only [hx,(abs_le.mp (h y (x+v) hy)).1]
  have hlo : 4096*(1+p.avg (fun i => f (X i+v))) ≤ ∑ j, p.probability (A j ∘ X) := by
    change _ ≤ ∑ j, p.avg (fun i => if A j (X i) then 1 else 0)
    rw [← Law.avg_sum]
    have hh := p.avg_mono (fun i _ => le_quant hN _ (abs_le.mp (hf (X i+v))).1 (abs_le.mp (hf (X i+v))).2)
    rw [Law.avg_smul,Law.avg_add,Law.avg_const] at hh
    exact hh
  have hup : (∑ j, p.probability (D j ∘ X)) ≤ 4096*(1+(p.avg (fun i => f (X i))+1/1000))+1 := by
    change (∑ j, p.avg (fun i => if D j (X i) then 1 else 0)) ≤ _
    rw [← Law.avg_sum]
    have hu (i : I) : -1 ≤ f (X i)+1/1000 := by linarith only [(abs_le.mp (hf (X i))).1]
    refine (p.avg_mono (fun i _ => quant_le (N := N) _ (hu i))).trans_eq ?_
    rw [Law.avg_add,Law.avg_smul,Law.avg_add,Law.avg_add,Law.avg_const,Law.avg_const]
  have he := sum_le_sum (s := univ) fun j _ => hq j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hN] at he
  linarith only [hlo,hup,he]

lemma both (hm : B.moves p X v t (1/1000000)) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (h : ∀ a b, B.near t (a-b) → |f a-f b| ≤ 1/1000) :
    |p.avg (fun i => f (X i+v)) - p.avg (fun i => f (X i))| ≤ 1/500 := by
  have one := one_aux (by norm_num : ((8192:ℕ):ℝ) = 8192) hm
  have hl := one (fun x => -f x) (by simpa only [abs_neg] using hf)
    (fun a b h' => by rw [neg_sub_neg,abs_sub_comm]; exact h _ _ h')
  have hneg (g : I → ℝ) : p.avg (fun i => -g i) = -p.avg g := by simp only [Law.avg,mul_neg,sum_neg_distrib]
  rw [hneg,hneg] at hl
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [one f hf h]⟩

lemma centered (hm : B.moves p X v t (1/1000000)) (χ : G →+ UnitAddCircle)
    (hχ : ∀ u, B.near t u → ‖turn (χ u)-1‖ ≤ 1/1000)
    (hs : 1/2 ≤ ‖transform p X χ‖) : ∃ x : ℝ, |x| ≤ 1/100 ∧ quotient x = χ v := by
  let f := fun g => turn (χ g)
  have hn (g) : ‖f g‖ = 1 := norm_turn _
  have hd (a b) (h : B.near t (a-b)) : ‖f a-f b‖ ≤ 1/1000 := by
    have he : f (a-b) * f b = f a := by
      unfold f
      rw [← turn_add,← map_add,sub_add_cancel]
    rw [← he,← sub_one_mul,norm_mul,hn,mul_one]
    exact hχ _ h
  have hre := both hm (fun x => (f x).re)
    (fun x => (Complex.abs_re_le_norm _).trans_eq (hn x))
    (fun a b h => by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hd _ _ h))
  have him := both hm (fun x => (f x).im)
    (fun x => (Complex.abs_im_le_norm _).trans_eq (hn x))
    (fun a b h => by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hd _ _ h))
  let Y := fun i => X i+v
  have he : transform p Y χ = transform p X χ * turn (χ v) := by
    simp only [transform,mean,Y,map_add,turn_add,sum_mul,mul_assoc]
  have hb : ‖transform p Y χ-transform p X χ‖ ≤ 1/500+1/500 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.sub_im,transform,transform,mean_re,mean_re,mean_im,mean_im]
    exact add_le_add hre him
  rw [he,← mul_sub_one,norm_mul] at hb
  apply unwrap
  linarith only [hb,mul_le_mul_of_nonneg_right hs (norm_nonneg (turn (χ v) - 1))]

#print axioms centered
end Transfer
end Cyclic.Orders.NearFour.Metric
end
