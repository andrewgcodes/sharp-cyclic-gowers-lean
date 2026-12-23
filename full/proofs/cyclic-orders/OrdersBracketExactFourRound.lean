import OrdersBracketExactFourErase

/-! Center the coefficients of the separately affine form on the
long columns. The integer nature of the two coefficient vectors makes
this valid even when the original linear substitution has large height. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable {r' s' : ℕ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'} {S : ZMod p × ZMod p → Prop}

def centered (a : ℝ) := a - ⌊a + 1/2⌋

lemma centered_sub (a : ℝ) : Integral (a - centered a) :=
  ⟨⌊a + 1/2⌋,by rw [centered,sub_sub_cancel]⟩

lemma centered_bound (a : ℝ) : |centered a| ≤ 1 := by
  unfold centered
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (a+1/2),Int.lt_floor_add_one (a+1/2)]

def rounded (q : ℕ) (F : BiAffine r s) (b : Fin r' → Vec r) (c : Fin s' → Vec s) :
    BiAffine r' s' where
  const := centered (q*F.const)
  left := Fintype.linearCombination ℝ (fun i => centered (q*F.left (b i)))
  right := Fintype.linearCombination ℝ (fun i => centered (q*F.right (c i)))
  bil := Fintype.linearCombination ℝ (fun i =>
    Fintype.linearCombination ℝ (fun j => centered (q*F.bil (b i) (c j))))

lemma rounded_eval (q : ℕ) (F : BiAffine r s) (b : Fin r' → Vec r)
    (c : Fin s' → Vec s) (x : Vec r') (y : Vec s') :
    (rounded q F b c).eval x y = centered (q*F.const) +
      (∑ i, x i * centered (q*F.left (b i))) +
      (∑ j, y j * centered (q*F.right (c j))) +
      ∑ i, x i * ∑ j, y j * centered (q*F.bil (b i) (c j)) := by
  simp only [BiAffine.eval,rounded,Fintype.linearCombination_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma combine_eval (q : ℕ) (F : BiAffine r s) (b : Fin r' → Vec r)
    (c : Fin s' → Vec s) (x : Coeff r') (y : Coeff s') :
    (q:ℝ) * F.eval (combine b x) (combine c y) = q*F.const +
      (∑ i, (x i:ℝ) * (q*F.left (b i))) +
      (∑ j, (y j:ℝ) * (q*F.right (c j))) +
      ∑ i, (x i:ℝ) * ∑ j, (y j:ℝ) * (q*F.bil (b i) (c j)) := by
  simp only [BiAffine.eval,combine_apply,map_sum,map_zsmul,LinearMap.sum_apply,
    LinearMap.smul_apply]
  simp only [zsmul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm (q:ℝ)]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma int_sum_mul {d : ℕ} {x : Coeff d} {a b : Fin d → ℝ}
    (h : ∀ i, Integral (a i - b i)) :
    Integral ((∑ i, (x i:ℝ) * a i) - ∑ i, (x i:ℝ) * b i) := by
  rw [← Finset.sum_sub_distrib]
  apply Integral.sum
  intro i
  rw [← mul_sub]
  exact Integral.mul ⟨x i,rfl⟩ (h i)

lemma int_add_sub {a b c d : ℝ} (h : Integral (a-c)) (h' : Integral (b-d)) :
    Integral (a+b-(c+d)) := by
  rw [add_sub_add_comm]
  exact h.add h'

theorem round_integral (q : ℕ) (F : BiAffine r s) (b : Fin r' → Vec r)
    (c : Fin s' → Vec s) (x : Coeff r') (y : Coeff s') :
    Integral ((q:ℝ) * F.eval (combine b x) (combine c y) -
      (rounded q F b c).eval (fun i => x i) (fun j => y j)) := by
  rw [combine_eval,rounded_eval]
  refine int_add_sub (int_add_sub (int_add_sub (centered_sub _) ?_) ?_) ?_
  · exact int_sum_mul (x := x) (fun _ => centered_sub _)
  · exact int_sum_mul (x := y) (fun _ => centered_sub _)
  exact int_sum_mul (x := x) fun _ => int_sum_mul (x := y) fun _ => centered_sub _

lemma sum_bound {L M : ℝ} {x f : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ L) (hf : ∀ i, |f i| ≤ M) :
    |∑ i, x i * f i| ≤ (d:ℝ) * (L*M) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul univ _ (L*M) ?_).trans_eq (by simp [nsmul_eq_mul])
  intro i _
  rw [abs_mul]
  exact mul_le_mul (hx _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

theorem round_bound (q : ℕ) (F : BiAffine r s) (b : Fin r' → Vec r)
    (c : Fin s' → Vec s) {x : Vec r'} {y : Vec s'} {L : ℝ}
    (hx : ∀ i, |x i| ≤ L) (hy : ∀ j, |y j| ≤ L) :
    |(rounded q F b c).eval x y| ≤ (1 + (r':ℝ)*L) * (1 + (s':ℝ)*L) := by
  rw [rounded_eval]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (centered_bound _)
        (sum_bound hx (fun _ => centered_bound _))))
      (sum_bound hy (fun _ => centered_bound _))))
    (sum_bound hx (fun _ => sum_bound hy (fun _ => centered_bound _)))).trans_eq ?_)
  ring

#print axioms round_integral
#print axioms round_bound
end Rechart
end Cyclic.Orders.NearFour.Exact
end
