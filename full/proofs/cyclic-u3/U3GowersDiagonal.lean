import U3GowersMix
import GowersAxis

/-! The two-dimensional restriction needs exactly two affine lines.
All coefficients use the Fourier convention with a minus sign. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

omit [NeZero p] in
theorem face_one (f : ZMod p → ℝ) (a : Fin 1 → ZMod p) :
    faceFn f a = row f (a 0) := by
  funext x
  have he : (univ : Finset (Finset (Fin 0))) = {∅} := by rw [← powerset_univ]; simp
  rw [faceFn,prod_vertices_succ (d := 0),he,prod_singleton,prod_singleton]
  simp [row]

theorem square_S (f : ZMod p → ℝ) (B : ZMod p → ZMod p → ℝ) :
    (𝔼 a, 𝔼 y, square f a y * B a y) =
      𝔼 h : Fin 2 → ZMod p, S f h * B (h 0) (h 1) := by
  conv_rhs => rw [Glue.axis_expect (d := 1) 1]
  have h0 (a : Fin 1 → ZMod p) (y : ZMod p) : Glue.axis (d := 1) 1 a y 0 = a 0 :=
    Glue.axis_other (d := 1) 1 a y 0
  simp only [Glue.S_axis,face_one,Glue.axis_same,h0]
  symm
  exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) (ZMod p)) _ _ (fun _ => rfl)

theorem square_energy (f : ZMod p → ℝ) :
    (𝔼 a, 𝔼 y, square f a y ^ 2) = U 3 (fun x => ↑(f x)) ^ 8 := by
  have he (h : Fin 2 → ZMod p) : square f (h 0) (h 1) = S f h := by
    have h0 : Glue.eraseAxis (d := 1) 1 h 0 = h 0 := rfl
    have ht := Glue.S_axis (d := 1) 1 (Glue.eraseAxis 1 h) f (h 1)
    rw [Glue.axis_erase,face_one,h0] at ht
    exact ht.symm
  simp only [sq]
  rw [square_S f (square f)]
  simp only [he,← sq]
  exact S_sq 2 f

def OnLines (D : ℕ) (L : ℝ) (B : ZMod p → ZMod p → ℝ) : Prop :=
  ∀ a u y v, Test D L (fun t => (↑(B (a+t*u) (y+t*v)) : ℂ))

variable {D : ℕ} {L η : ℝ}

theorem line_product [Fact (Nat.Prime p)] {B : ZMod p → ZMod p → ℝ}
    (ht : OnLines D L B) (hL : 0 ≤ L) (a : Fin 2 → ZMod p)
    (b : Fin (copiesDiag 2) → ZMod p) :
    Test (D+D) (L+L) (fun t => (↑(diagonalProduct (fun z => B (z 0) (z 1)) a b t) : ℂ)) := by
  let F := fun (j : Fin (copiesDiag 2)) (t : ZMod p) =>
    (↑(B (a 0 + (commonSlope 2 * t + b j)) (a 1 + (commonSlope 2 * t + b j))) : ℂ)
  have hF (j) : Test D L (F j) := by
    have he (x t : ZMod p) : x + b j + t * commonSlope 2 = x + (commonSlope 2 * t + b j) := by
      ring
    simpa only [F,he] using ht (a 0+b j) (commonSlope 2) (a 1+b j) (commonSlope 2)
  have hx : (fun t => (↑(diagonalProduct (fun z => B (z 0) (z 1)) a b t) : ℂ)) =
      fun t => F (0 : Fin 2) t * F (1 : Fin 2) t := by
    funext t
    rw [diagonalProduct,Complex.ofReal_prod]
    exact Fin.prod_univ_two (fun i => F i t)
  rw [hx]
  exact (hF _).mul (hF _) hL hL

theorem diagonal_test [Fact (Nat.Prime p)] (hp : 2 < p)
    {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {B : ZMod p → ZMod p → ℝ} (hb : ∀ a y, |B a y| ≤ 1)
    (ht : OnLines D L B) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hc : η ≤ 𝔼 a, 𝔼 y, square f a y * B a y) :
    ∃ F, Test (D+D+1) (L+L+8) F ∧ η^4 ≤ corr (fun x => ↑(f x)) F := by
  rw [square_S] at hc
  let B' := fun z : Fin 2 → ZMod p => B (z 0) (z 1)
  obtain ⟨a,b,he⟩ := diagonal_lemma (d := 2) (by decide) hp hf (B := B') hη hc
  let G := diagonalProduct B' a b
  have hg : ∀ x, |G x| ≤ 1 := diagonalProduct_bound (fun z => hb (z 0) (z 1)) a b
  let g := fun x => (↑(f x * G x) : ℂ)
  have h1 (x) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hg _)
  obtain ⟨ξ,hξ⟩ := U2_correlation h1
  refine ⟨_, (line_product ht hL a b).mul (Test.chi ξ).conj (by positivity) (by norm_num), ?_⟩
  have hh := (pow_le_pow_left₀ (pow_nonneg hη _) he 2).trans hξ
  rw [← pow_mul, show copiesDiag 2 * 2 = 4 by decide] at hh
  simpa only [corr,hat,g,G,B',Complex.ofReal_mul,mul_assoc] using hh

#print axioms square_energy
#print axioms diagonal_test
end Cyclic.U3.Analytic
