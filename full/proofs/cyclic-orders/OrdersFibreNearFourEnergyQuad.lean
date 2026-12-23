import OrdersFibreNearFourEnergyDefs
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Ordered quadruple counts, their symmetries, and the mixed energy
bound from two rounds of Cauchy–Schwarz. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Energy
open Cube (len len_pos len_nonneg len_mono)
open Fourier (power signal)
variable {G : Type} [AddCommGroup G] [Fintype G]
  {A B C D S T X Y : Finset (Fourier.Char G)}

def quad (A B C D : Finset (Fourier.Char G)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, ∑ w ∈ D, if x+y=z+w then (1:ℝ) else 0

def E (A : Finset (Fourier.Char G)) := quad A A A A

section
omit [Fintype G]

lemma nn (A B C D : Finset (Fourier.Char G)) : 0 ≤ quad A B C D := by
  unfold quad
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by split <;> norm_num

lemma first (A B C D : Finset (Fourier.Char G)) : quad A B C D = quad B A C D := by
  unfold quad
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [add_comm x y]

lemma last (A B C D : Finset (Fourier.Char G)) : quad A B C D = quad A B D C := by
  unfold quad
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  rw [add_comm z w]

lemma swap (A B C D : Finset (Fourier.Char G)) : quad A B C D = quad C D A B := by
  have hp (P Q R S : Finset (Fourier.Char G)) : quad P Q R S =
      ∑ x ∈ P ×ˢ Q, ∑ y ∈ R ×ˢ S, if x.1 + x.2 = y.1 + y.2 then (1:ℝ) else 0 := by
    simp only [sum_product,quad]
  rw [hp,hp,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    simp only [eq_comm (a := y.1+y.2) (b := x.1+x.2)]

lemma mono (hA : A ⊆ X) (B C D : Finset (Fourier.Char G)) :
    quad A B C D ≤ quad X B C D := by
  unfold quad
  apply sum_le_sum_of_subset_of_nonneg hA
  exact fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by split <;> norm_num

lemma sub_first (hX : X ⊆ A) (B C D : Finset (Fourier.Char G)) :
    quad A B C D - quad (A \ X) B C D = quad X B C D := by
  rw [sub_eq_iff_eq_add,add_comm]
  exact (sum_sdiff hX).symm

end

lemma expansion (A B C D : Finset (Fourier.Char G)) :
    (quad A B C D:ℂ) = 𝔼 u, (signal A u * signal B u) * conj (signal C u * signal D u) := by
  have he (a b c d : Fourier.Char G) (u : G) :
      (a u * b u) * conj (c u * d u) = (a+b-(c+d)) u := by
    rw [AddChar.sub_apply,AddChar.map_neg_eq_conj,AddChar.add_apply,AddChar.add_apply]
  have hx (u : G) (P Q : Finset (Fourier.Char G)) :
      signal P u * signal Q u = ∑ a ∈ P, ∑ b ∈ Q, a u * b u := by
    rw [signal,signal,sum_mul]
    simp only [mul_sum]
  have hh (u : G) : (signal A u * signal B u) * conj (signal C u * signal D u) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, (a+b-(c+d)) u := by
    rw [hx,hx,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [map_sum,mul_sum,he]
  simp only [hh,expect_sum_comm,AddChar.expect_eq_ite,sub_eq_zero]
  simp [quad]

lemma formula (A : Finset (Fourier.Char G)) : E A = 𝔼 u, (power A u)^2 := by
  apply Complex.ofReal_inj.mp
  rw [E,expansion,Complex.ofReal_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [Complex.ofReal_pow,power, Fourier.norm_square,map_mul]
  ring

lemma four (A : Finset (Fourier.Char G)) :
    Fintype.card G * E A = Fourier.fourth A := by
  rw [formula,Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (by positivity : (Fintype.card G:ℝ) ≠ 0)]
  rfl

lemma pos (h : A.Nonempty) : 0 < E A := by
  have he := Fourier.fourth_pos A h
  rw [← four] at he
  exact pos_of_mul_pos_right he (Nat.cast_nonneg _)

lemma lower (A : Finset (Fourier.Char G)) : len A ^ 4 ≤ len (A+A) * E A := by
  have h := Fourier.fourth_lower A
  rw [← four,mul_left_comm (↑(A+A).card:ℝ)] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma upper (A : Finset (Fourier.Char G)) : E A ≤ len A ^ 3 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card G)
  rw [four,show Fintype.card G * len A ^ 3 =
    (len A)^2 * ((Fintype.card G:ℝ)*A.card) by unfold len; ring,
    ← Fourier.total_power, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Fourier.power_bound A x) (Fourier.power_nonneg _ _)

lemma pair (A B : Finset (Fourier.Char G)) :
    (𝔼 x, ‖signal A x * signal B x‖^2)^2 ≤ E A * E B := by
  rw [formula,formula]
  simp only [norm_mul,mul_pow]
  exact expect_mul_sq_le_sq_mul_sq univ (power A) (power B)

lemma mixed (A B C D : Finset (Fourier.Char G)) :
    quad A B C D ^ 4 ≤ E A * E B * (E C * E D) := by
  have h : quad A B C D ≤ 𝔼 u, ‖signal A u * signal B u‖ * ‖signal C u * signal D u‖ := by
    rw [← abs_of_nonneg (nn A B C D),← Real.norm_eq_abs,← Complex.norm_real,expansion]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact expect_le_expect fun _ _ => by rw [norm_mul, Complex.norm_conj]
  have hh := (pow_le_pow_left₀ (nn A B C D) h 2).trans
    (expect_mul_sq_le_sq_mul_sq univ _ _)
  rw [show 4 = 2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
  rw [mul_pow]
  exact mul_le_mul (pair A B) (pair C D) (sq_nonneg _)
    (mul_nonneg (nn _ _ _ _) (nn _ _ _ _))

#print axioms mixed
end Energy
end Cyclic.Orders.NearFour
end
