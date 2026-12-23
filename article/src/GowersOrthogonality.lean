import GowersGraph
import CubeHierarchy

/-! Character orthogonality converts the averaged U³ mass exactly into the
internal three-cube count used by the hierarchy theorem. -/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open Counting
open scoped Classical
variable {p : ℕ} [NeZero p]

theorem pr_expect {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    Cube.pr P = 𝔼 x, if P x then (1:ℝ) else 0 := by
  rw [Cube.pr_num, num_sum, Fintype.expect_eq_sum_div_card]
  rfl

def gate (P : Prop) (a y : ZMod p) : ℂ := if P then conj (chi a y) else 0

theorem gate_sub (P Q : Prop) (a b y : ZMod p) :
    gate P a y * conj (gate Q b y) = gate (P ∧ Q) (a-b) y := by
  have hs : chi (a-b) y = chi a y * conj (chi b y) := by
    rw [sub_eq_add_neg, chi, add_mul, AddChar.map_add_eq_mul]
    exact congrArg _ (chi_neg_left b y)
  by_cases hP : P <;> by_cases hQ : Q <;> simp [gate, hP, hQ, hs]

theorem gate_mean (P : Prop) (a : ZMod p) :
    (𝔼 y, gate P a y) = if P ∧ a = 0 then (1:ℂ) else 0 := by
  by_cases hP : P
  · simp only [gate, hP, if_true, ← conj_expect, chi_expect, true_and]
    split <;> simp
  · simp [gate, hP]

omit [Fintype H] in
theorem phase_cube (A : H → Prop) (ξ : H → ZMod p) (x a b c : H) (h : Fin 0 → H)
    (y : ZMod p) :
    cube (fun _ => graphPhase A ξ y) (Fin.cons a (Fin.cons b (Fin.cons c h))) x =
    gate (Cube.internal A (x,a,b,c)) (Cube.delta ξ (x,a,b,c)) y := by
  have he (z : H) : graphPhase A ξ y z = gate (A z) (ξ z) y := rfl
  simp only [cube_cons, cube_zero, he, gate_sub]
  have hv : Cube.internal A (x,a,b,c) =
      (((A x ∧ A (x+c)) ∧ (A (x+b) ∧ A (x+b+c))) ∧
        ((A (x+a) ∧ A (x+a+c)) ∧ (A (x+a+b) ∧ A (x+a+b+c)))) := by
    apply propext
    rw [Cube.vtx, Cube.inCube]
    tauto
  rw [hv]
  simp only [Cube.delta, Cube.alt, Cube.vertex, Cube.shift, Cube.addAt, Bool.false_eq_true,
    if_true, if_false, zero_add, add_zero, add_assoc]

theorem graph_orthogonality (A : H → Prop) (ξ : H → ZMod p) :
    (𝔼 y, U 3 (graphPhase A ξ y)^8) = Cube.pr (Cube.valid A ξ) := by
  apply Complex.ofReal_inj.mp
  have he (y : ZMod p) : (↑(U 3 (graphPhase A ξ y)^8) : ℂ) =
      mixed (fun _ : Slots 3 => graphPhase A ξ y) := U_pow (d := 3) (by decide) _
  rw [Complex.ofReal_expect, pr_expect, Complex.ofReal_expect]
  simp only [he, mixed]
  conv_lhs =>
    arg 2
    ext y
    rw [expect_comm]
  rw [expect_comm, expect_prod]
  refine expect_congr rfl fun x _ => ?_
  conv_lhs => arg 2; ext y; rw [expect_cons (d := 2)]
  rw [expect_comm, expect_prod]
  refine expect_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext y; rw [expect_cons (d := 1)]
  rw [expect_comm, expect_prod]
  refine expect_congr rfl fun b _ => ?_
  conv_lhs => arg 2; ext y; rw [expect_cons (d := 0)]
  rw [expect_comm]
  refine expect_congr rfl fun c _ => ?_
  simp only [phase_cube, Fintype.expect_const, gate_mean, Cube.delta_zero]
  by_cases hv : Cube.valid A ξ (x,a,b,c)
  · rw [if_pos hv, Complex.ofReal_one]
    exact if_pos hv
  · rw [if_neg hv, Complex.ofReal_zero]
    exact if_neg hv

theorem graph_cubes {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (hd : d ≤ 2)
    {A : Args d (ZMod p) → Prop} {ξ : Args d (ZMod p) → ZMod p}
    {η : ℝ} (hη : 0 ≤ η) (ha : η ≤ Cube.pr A)
    (hm : ∀ a, A a → η ≤ freqMass f a (ξ a)) :
    (η^2)^(2^(2^d)*8) ≤ Cube.pr (Cube.valid A ξ) := by
  rw [← graph_orthogonality]
  rw [pr_expect] at ha
  exact graph_U3 hf hd hη ha hm

#print axioms graph_orthogonality
#print axioms graph_cubes
end Cyclic.Gowers
