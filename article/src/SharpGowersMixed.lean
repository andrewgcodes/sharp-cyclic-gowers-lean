import SharpGowersPeaks
import SharpCoord

/-! The mixed graph estimates in derivative orders one and two.
The order-one bound allows arbitrary additive maps in the shifts. -/

noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
open scoped Classical
open Gowers (U delta)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]

theorem U2_twist (R : Grid p d → ℂ) (k : Grid p d) (A : Endo p d) :
    U 2 (fun x => R x * conj (char k (A x))) = U 2 R := by
  have he (z : Grid p d) : delta z (fun x => R x * conj (char k (A x))) =
      fun x => char k (A z) * delta z R x := by
    funext x
    simp only [delta,map_add,char_add,map_mul,Complex.conj_conj]
    linear_combination R x * conj (R (x+z)) * char k (A z) * char_mul_conj k (A x)
  apply (pow_left_inj₀ (Gowers.U_nonneg _ _) (Gowers.U_nonneg _ _)
    (show (2:ℕ)^(1+1) ≠ 0 by decide)).mp
  change U (1+1) _ ^ _ = U (1+1) _ ^ _
  rw [Gowers.U_succ (by decide),Gowers.U_succ (by decide)]
  simp only [he,Gowers.U_const_mul,norm_char,one_mul]

theorem restricted (R F : Grid p d → ℂ) (A : Endo p d) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖𝔼 x, R x * 𝔼 y, delta (A x) F y‖ ≤ U 2 R := by
  have he : (𝔼 x, R x * 𝔼 y, delta (A x) F y) =
      ∑ k, (↑(‖gridHat F k‖^2) : ℂ) * 𝔼 x, R x * conj (char k (A x)) := by
    simp only [delta_expansion,mul_sum,expect_sum_comm,mul_expect]
    exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  rw [he]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_of_le_one_left (Gowers.U_nonneg 2 R) (spectrum_mass hF))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Gowers.U_mean_le 2 _).trans_eq (U2_twist R k A)

theorem single_score {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (A : Endo p d) (P : Grid p d → Prop) (q : Grid p d → Z d) (z : Grid p d) :
    ‖score (fun x => delta (A x) f) P q z‖ ≤ U 2 (mask P q z) := by
  unfold score
  simp only [delta_comm z]
  exact restricted _ _ A (delta_unit hf z)

abbrev Pair (p d : ℕ) := Fin 2 → Grid p d

def row (f : Grid p d → ℂ) (u : Pair p d) := delta (u 0) (delta (u 1) f)

theorem pair_expect (F : Pair p d → ℝ) :
    (𝔼 u, F u) = 𝔼 a, 𝔼 b, F ![a,b] := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_expect,Gowers.expect_cons (d := 1), Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [Gowers.expect_cons (d := 0),Complex.ofReal_expect]
  refine expect_congr rfl fun b _ => ?_
  have he (h : Fin 0 → Grid p d) :
      Fin.cons a (Fin.cons b h) = (![a,b] : Fin 2 → Grid p d) := by
    funext j; fin_cases j <;> rfl
  simp only [he,Fintype.expect_const]

theorem row_mean (f : Grid p d → ℂ) :
    (𝔼 u : Pair p d, U 2 (row f u)^4) = U 4 f ^ 16 := by
  rw [pair_expect,expect_comm]
  have h3 (g : Grid p d → ℂ) : U 3 g ^ 8 = 𝔼 x, U 2 (delta x g)^4 :=
    Gowers.U_succ (d := 2) (by decide) g
  have h4 : U 4 f ^ 16 = 𝔼 y, U 3 (delta y f)^8 :=
    Gowers.U_succ (d := 3) (by decide) f
  rw [h4]
  simp only [h3]
  rfl

omit [NeZero p] in
theorem row_cube (f : Grid p d → ℂ) (z : Grid p d) (u : Pair p d) (x : Grid p d) :
    delta z (row f u) x = Gowers.cube (fun _ => delta z f) u x := by
  have he : Fin.cons (u 0) (Fin.cons (u 1) (fun _ : Fin 0 => 0)) = u := by
    funext i; fin_cases i <;> rfl
  conv_rhs => rw [← he,Gowers.cube_cons,Gowers.cube_cons,Gowers.cube_cons]
  rw [row,delta_comm z,delta_comm z]
  simp only [Gowers.cube_zero]
  rfl

theorem double_score {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (P : Pair p d → Prop) (q : Pair p d → Z d) (z : Grid p d) :
    ‖score (row f) P q z‖^16 ≤ U 3 (mask P q z) := by
  let g := fun (w : Gowers.Slots 2) (x : Grid p d) => Gowers.twist w.card (delta z f x)
  have hg : Gowers.SlotsBdd g := by
    intro w x
    unfold g
    rw [Gowers.norm_twist]
    exact delta_unit hf _ _
  have he : score (row f) P q z = Gowers.form (mask P q z) g := by
    unfold score
    simp only [row_cube,mul_expect]
    rfl
  rw [he]
  exact Gowers.graph_bound (mask_unit _ _ _) hg

#print axioms single_score
#print axioms double_score
end Cyclic.Sharp.Select
