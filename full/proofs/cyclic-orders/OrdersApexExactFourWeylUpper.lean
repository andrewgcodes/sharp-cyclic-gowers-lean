import OrdersApexExactFourWeylLower

/-! A weighted Cauchy estimate for the two-variable phase. The
auxiliary tensor may be any average of bounded rank-one kernels. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Weyl
open Finset Gowers
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

variable {T X : Type} [Fintype T] [Fintype X] {w : T → ℝ}
  {a : T → ℂ} (K : T → T → ℂ)

lemma weighted_cs (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) = 1) (ha : ∀ i, ‖a i‖ ≤ w i)
    (F : T → ℂ) :
    ‖𝔼 i, F i * conj (a i)‖^2 ≤ 𝔼 i, w i * ‖F i‖^2 := by
  let u := fun i => Real.sqrt (w i)
  let v := fun i => Real.sqrt (w i) * ‖F i‖
  have h₁ : ‖𝔼 i, F i * conj (a i)‖ ≤ 𝔼 i, u i * v i := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
    intro i _
    rw [norm_mul,Complex.norm_conj,mul_comm]
    unfold u v
    rw [← mul_assoc,← sq,Real.sq_sqrt (hw i)]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    ((expect_mul_sq_le_sq_mul_sq univ u v).trans_eq ?_)
  simp only [u,v,mul_pow,fun i => Real.sq_sqrt (hw i),hm,one_mul]

def form (a : T → ℂ) (K : T → T → ℂ) :=
  𝔼 i, 𝔼 j, a i * conj (a j) * K i j

def test (w : T → ℝ) (K : T → T → ℂ) :=
  𝔼 i, 𝔼 j, w i * w j * ‖𝔼 v, (w v:ℂ) * K i v * conj (K j v)‖

lemma expand_weighted (w : T → ℝ) (a : T → ℂ) :
    (↑(𝔼 v, w v * ‖𝔼 i, a i * K i v‖^2) : ℂ) =
      𝔼 i, 𝔼 j, a i * conj (a j) * 𝔼 v, (w v:ℂ) * K i v * conj (K j v) := by
  simp only [Complex.ofReal_expect,Complex.ofReal_mul,abs_sq,mul_expect]
  rw [exchange]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  rw [map_mul]
  ring

lemma form_bound (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) = 1)
    (ha : ∀ i, ‖a i‖ ≤ w i) : ‖form a K‖^2 ≤ test w K := by
  have heq : form a K = 𝔼 j, (𝔼 i, a i * K i j) * conj (a j) := by
    rw [form,expect_comm]
    apply expect_congr rfl
    intro j _
    rw [expect_mul]
    apply expect_congr rfl
    intro i _
    ring
  rw [heq]
  refine (weighted_cs hw hm ha _).trans ?_
  have hpos : 0 ≤ 𝔼 v, w v * ‖𝔼 i, a i * K i v‖^2 :=
    expect_nonneg fun v _ => mul_nonneg (hw v) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hpos,← Complex.norm_real,expand_weighted]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
  intro i _
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
  intro j _
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha i) (ha j) (norm_nonneg _) (hw _)) (norm_nonneg _)

theorem average_bound [Nonempty X] (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) = 1)
    (ha : ∀ i, ‖a i‖ ≤ w i) (F : T → X → ℂ) (hf : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖𝔼 i, 𝔼 j, a i * conj (a j) * (K i j * 𝔼 x, F i x * conj (F j x))‖^2 ≤
      test w K := by
  let b := fun x i => a i * F i x
  have hb (x i) : ‖b x i‖ ≤ w i := by
    unfold b
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf i x)).trans (ha i)
  have heq : (𝔼 i, 𝔼 j, a i * conj (a j) * (K i j * 𝔼 x, F i x * conj (F j x))) =
      𝔼 x, form (b x) K := by
    unfold form b
    rw [exchange]
    simp only [mul_expect]
    refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
    rw [map_mul]
    ring
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ‖form (b x) K‖) univ_nonempty
  rw [heq]
  have hmax := (RCLike.norm_expect_le (K := ℂ) (f := fun y => form (b y) K)
    (s := univ)).trans (expect_le univ_nonempty hx)
  exact (pow_le_pow_left₀ (norm_nonneg _) hmax 2).trans (form_bound K hw hm (hb x))

#print axioms form_bound
#print axioms average_bound
end Cyclic.Orders.NearFour.Exact.Weyl
end
