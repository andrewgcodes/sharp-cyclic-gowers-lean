import OrdersRectFlagPhase
import OrdersMomentsFlagAdapter
import OrdersCoefficientsFlagBox
import OrdersControlFlagDefs

/-! Bounds uniform over all modulation parameters. The base patch
supports every mixed product, including products with cancellation. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps Z Grid)
open Control.Period (phase_norm)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p m M n k r l : ℕ} [NeZero p]
  {U : Fin m → ZMod p} {u : ZMod p → Z m} {γ : Fin k → ZMod p}
  {V : Finset (Z m)} {ρ : ZMod p → Z m → ℝ} {w : ZMod p → ℝ}
  {H : Finset (Z m)} {j : Word r → ZMod p → ℝ}

lemma predict_up (h : Predictor n u γ V ρ w H) (hl : n ≤ l) :
    Predictor l u γ V ρ w H where
  size := h.size.trans hl
  bound v hv i := (h.bound v hv i).trans (Nat.pow_le_pow_right (by decide) hl)
  nn := h.nn
  mass := h.mass
  support := h.support
  lip x y δ hd hg := (h.lip x y δ hd hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hd)
  regular := (show (Cube.values (defect u)).card ≤ 2^n from h.regular).trans
    (Nat.pow_le_pow_right (by decide) hl)
  pos := h.pos
  mean := h.mean
  fourier ξ hξ := box_mono (h.fourier ξ hξ) hl
  small := h.small.trans (Nat.pow_le_pow_right (by decide) hl)
  frequent := (eps_le hl).trans h.frequent

def masks (U : Fin m → ZMod p) (P : Form r m) (j : Word r → ZMod p → ℝ)
    (V : Finset (Z m)) (ρ : ZMod p → Z m → ℝ) [NeZero M] (b : Aux M m r) :=
  gauge U (fun x => P (fun _ => x)) j (fun v : V => v.val) (fun x v => ρ x v.val) b

variable [NeZero M]

lemma bounded (h : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (P : Form r m) (b : Aux M m r) (a : Word r) : Bdd (masks U P j V ρ b a) := by
  intro x
  rw [masks,gauge,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((hj a).nn x)]
  apply mul_le_one₀ ((hj a).le _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phase_norm,alpha_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.nn x _)]
  exact (h.mass_subtype x).le

lemma corner_bound (h : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (P : Form r m) (b : Aux M m r) (z : X p r) : Bdd (corner (masks U P j V ρ b) z) := by
  intro x
  rw [corner,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun a _ => by
    rw [norm_twist]
    exact bounded h hj P b a _)

omit [NeZero p] in
lemma base_support (P : Form r m) (b : Aux M m r) (z : X p r) (x : ZMod p)
    (hx : corner (masks U P j V ρ b) z x ≠ 0) : j ∅ x ≠ 0 := by
  intro h
  apply hx
  apply prod_eq_zero (mem_univ ∅)
  simp [masks,gauge,vertex,h]

lemma observed {B : ℕ}
    (hobs : ∀ (j : ZMod p → ℝ), Patch U ((2:ℝ)^n) j →
      ∀ (P : Form r m) (α : ↥V → ℂ), (∀ v, ‖α v‖ = 1) →
        Observation (r+1) B (B*n^r) (B*n)
          (fun x => (j x : ℂ) * ∑ v : V, (ρ x v.val : ℂ) *
            (e (P (fun _ => centered U x + realDigit v.val)) * α v)))
    (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (P : Form r m) (b : Aux M m r) (a : Word r) :
    Observation (r+1) B (B*n^r) (B*n) (masks U P j V ρ b a) :=
  hobs (j a) (hj a) P (fun v => alpha b.1 b.2 a v.val) (fun _ => alpha_norm _ _ _ _)

#print axioms bounded
#print axioms observed
end Cyclic.Orders.Flag.Coherence
end
