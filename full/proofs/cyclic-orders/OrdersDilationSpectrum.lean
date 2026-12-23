import OrdersDilationRandom

/-! Absolute Fourier error controls all output residues at once.
The upper bound does not require a union over the ambient cycle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {p B r M : ℕ} [Fact (Nat.Prime p)] [NeZero B]

def gate (S : ZMod p → Prop) (x : ZMod p) := if S x then (1:ℂ) else 0

def mass (S : ZMod p → Prop) (u : ZMod p) := ‖hat (gate S) u‖^2

lemma mass_nn (S : ZMod p → Prop) (u : ZMod p) : 0 ≤ mass S u := sq_nonneg _

lemma total (S : ZMod p → Prop) : ∑ u, mass S u = pr S := by
  unfold mass
  rw [parseval,pr_expect]
  refine expect_congr rfl fun x _ => ?_
  unfold gate
  split <;> simp

lemma mass_zero (S : ZMod p → Prop) : mass S 0 = pr S ^ 2 := by
  have h : hat (gate S) 0 = (pr S:ℂ) := by
    rw [hat,pr_expect,Complex.ofReal_expect]
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : S x <;> simp [chi,gate,hx]
  rw [mass,h,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma support (S : ZMod p → Prop) (u : ZMod p) (h : autocorr (gate S) u ≠ 0) :
    ∃ a b, S a ∧ S b ∧ a-b=u := by
  by_contra! hf
  apply h
  rw [autocorr]
  have he (x) : conj (gate S x) * gate S (x+u) = 0 := by
    by_cases hx : S x
    · have hy : ¬ S (x+u) := fun hy => hf _ _ hy hx (by abel)
      simp [gate,hy]
    simp [gate,hx]
  simp_rw [he]
  simp

def term (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r)
    (t : ZMod p) (z : ZMod p × ZMod p) : ℂ :=
  ((mass S z.1 * mass S z.2:ℝ):ℂ) * chi z.1 t *
    bias B s.2 (z.2 - mult s.1 * z.1)

def signal (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r) (t : ZMod p) :=
  𝔼 c : Strings B r, autocorr (gate S) (t - mult s.1*code s.2 c) * autocorr (gate S) (code s.2 c)

lemma split_char (u v t y a : ZMod p) :
    chi u (t - a*y) * chi v y = chi u t * chi (v - a*u) y := by
  rw [chi_sub]
  have h : chi (v - a*u) y = chi v y * conj (chi u (a*y)) := by
    rw [chi,chi,chi,sub_mul,show (a:ZMod p)*u*y=u*(a*y) by ring,sub_eq_add_neg,
      AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  rw [h]; ring

lemma expansion (B : ℕ) [NeZero B] (S : ZMod p → Prop) (s : Seed p M r) (t : ZMod p) :
    signal S B s t = ∑ z, term S B s t z := by
  unfold signal
  simp only [autocorr_expansion,sum_mul,mul_sum,expect_sum_comm,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [term,bias,mul_expect]
  refine expect_congr rfl fun c _ => ?_
  simp only [mass,Complex.ofReal_mul]
  rw [mul_mul_mul_comm,split_char]; ring

lemma origin (B : ℕ) [NeZero B] (S : ZMod p → Prop) (s : Seed p M r) (t : ZMod p) :
    term S B s t 0 = ((pr S ^ 4:ℝ):ℂ) := by
  simp [term,bias,mass_zero,chi]
  ring

end Cyclic.Orders.Joint.Dilation
end
