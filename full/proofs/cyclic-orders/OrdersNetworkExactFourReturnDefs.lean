import OrdersLayersExactFourOutput
import OrdersGowersNearFour
import OrdersCoefficientsExactFourTest

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing

abbrev Pair (p : ℕ) := ZMod p × ZMod p

def smooth (w : ZMod p → ℝ) (g : ZMod p → ℂ) (x : ZMod p) :=
  𝔼 y, (w y:ℂ) * g (x+y)

def score (w : ZMod p → ℝ) (F : Fin 4 → ZMod p → ℂ) : ℝ :=
  𝔼 h : Pair p, 𝔼 x, ‖smooth w (Cubic.mixed F h) x‖^2

def erase (f : ZMod p → ℝ) (B : Fin 4 → ZMod p → ℂ) (a : ZMod p) (i : Fin 4) (x : ZMod p) :=
  (f x:ℂ) * conj (B i (a+x))

omit [NeZero p] in
lemma erase_unit {B : Fin 4 → ZMod p → ℂ} (hb : ∀ i, Bdd (B i)) {f : ZMod p → ℝ}
    (hf : Glue.unit f) (a i) : Bdd (erase f B a i) := by
  intro x
  rw [erase,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
  exact mul_le_one₀ (hf x) (norm_nonneg _) (hb i _)

omit [NeZero p] in
lemma mixed_bound {B : Fin 4 → ZMod p → ℂ} (hb : ∀ i, Bdd (B i)) (h : Pair p) :
    Bdd (Cubic.mixed B h) := by
  intro x
  simp only [Cubic.mixed,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _))
    (norm_nonneg _) (hb _ _)) (norm_nonneg _) (hb _ _)

omit [NeZero p] in
lemma mixed_self (f : ZMod p → ℂ) (h : Pair p) :
    Cubic.mixed (fun _ => f) h = delta h.1 (delta h.2 f) := by
  funext x
  simp only [Cubic.mixed,delta,map_mul,starRingEnd_apply,star_star]
  ring

omit [NeZero p] in
lemma mixed_erase (f : ZMod p → ℝ) (B : Fin 4 → ZMod p → ℂ) (a : ZMod p) (h : Pair p)
    (x : ZMod p) :
    Cubic.mixed (erase f B a) h x =
      ↑(faceFn f ![h.1,h.2] x) * conj (Cubic.mixed B h (a+x)) := by
  rw [Spectrum.face_two]
  simp only [Cubic.mixed,erase,U3.Analytic.row,Complex.ofReal_mul,
    map_mul,Complex.conj_ofReal,← add_assoc,Complex.conj_conj]
  ring

lemma chi_conj (ξ y : ZMod p) : chi ξ y * conj (chi ξ y) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]

lemma smooth_bound (hw : Kernel γ n L w) {g : ZMod p → ℂ} (hg : Bdd g) (x) :
    ‖smooth w g x‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply le_trans _ hw.mean.le
  apply expect_le_expect
  intro y _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.pos y).le]
  exact mul_le_of_le_one_right (hw.pos y).le (hg _)

#print axioms mixed_erase
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
