import OrdersControlFlagDefs
import OrdersControlFlagPhase

/-! The predictor enters through its total variation and its unit
mass only. There is no loss proportional to the alphabet size. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Control.Period (phase_norm)
variable {p m k n r : ℕ} [NeZero p]
  {U : Fin m → ZMod p} {j : ZMod p → ℝ}
  {u : ZMod p → Sharp.Z m} {γ : Fin k → ZMod p}
  {V D : Finset (Sharp.Z m)} {ρ : ZMod p → Sharp.Z m → ℝ}
  {w : ZMod p → ℝ} {C : Vec m → ℝ} {α : ↥V → ℂ}

def digit (v : Sharp.Z m) : Vec m := fun i => v i
def arg (U : Fin m → ZMod p) (x : ZMod p) (v : Sharp.Z m) := centered U x + digit v

def mix (U : Fin m → ZMod p) (ρ : ZMod p → Sharp.Z m → ℝ) (C : Vec m → ℝ)
    (α : ↥V → ℂ) (x : ZMod p) :=
  ∑ v : ↥V, (ρ x v.val : ℂ) * (Gowers.e (C (arg U x v.val)) * α v)

def mask (U : Fin m → ZMod p) (j : ZMod p → ℝ) (ρ : ZMod p → Sharp.Z m → ℝ)
    (C : Vec m → ℝ) (α : ↥V → ℂ) (x : ZMod p) :=
  (j x : ℂ) * mix U ρ C α x

lemma arg_int (U : Fin m → ZMod p) (x a : ZMod p) (v : Sharp.Z m) :
    integral (arg U (x+a) v + path U a x.val) := by
  rw [arg,add_right_comm]
  exact add_int (path_int _ _ _) (fun i => ⟨v i,rfl⟩)

lemma arg_bound (h : Predictor n u γ V ρ w D) (v : ↥V) (x : ZMod p) :
    ‖arg U x v.val‖ ≤ 2*(2:ℝ)^n := by
  have hn : ‖digit v.val‖ ≤ (2:ℝ)^n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2^n)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have ht : |v.val i| ≤ (2:ℤ)^n := by
      rw [Int.abs_eq_natAbs];exact_mod_cast h.bound _ v.property i
    change |(v.val i:ℝ)| ≤ _
    exact_mod_cast ht
  have hu : ‖centered U x‖ ≤ 1/2 := CenterGuard.half U x
  exact (norm_add_le _ _).trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)])

lemma mix_norm (h : Predictor n u γ V ρ w D) (ha : ∀ v, ‖α v‖ = 1) (x : ZMod p) :
    ‖mix U ρ C α x‖ ≤ 1 := by
  unfold mix
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nn x _)]
  exact (h.mass_subtype x).le

lemma mask_norm (h : Predictor n u γ V ρ w D) (ha : ∀ v, ‖α v‖ = 1)
    (hj : Patch U ((2:ℝ)^n) j) (x : ZMod p) : ‖mask U j ρ C α x‖ ≤ 1 := by
  rw [mask,norm_mul]
  exact mul_le_one₀ (hj.stable.2.2.1 x) (norm_nonneg _) (mix_norm h ha x)

lemma mix_difference (h : Predictor n u γ V ρ w D) (ha : ∀ v, ‖α v‖ = 1)
    {x y : ZMod p} {ε L : ℝ} (he : 0 ≤ ε) (hγ : ‖centered γ (y-x)‖ ≤ ε)
    (hc : ∀ v : ↥V, ‖Gowers.e (C (arg U x v.val)) - Gowers.e (C (arg U y v.val))‖ ≤ L) :
    ‖mix U ρ C α x - mix U ρ C α y‖ ≤ (2:ℝ)^n * ε + L := by
  have ht := h.lip_subtype x y ε he (fun i => (abs_coord_le (centered γ (y-x)) i).trans hγ)
  let e := fun a (v : ↥V) => Gowers.e (C (arg U a v.val)) * α v
  have he' (a) (v) : ‖e a v‖ = 1 := by unfold e; rw [norm_mul,phase_norm,ha,one_mul]
  have hdiff (v : ↥V) : ‖(ρ x v.val:ℂ)*e x v - (ρ y v.val:ℂ)*e y v‖ ≤
      |ρ y v.val-ρ x v.val| + ρ x v.val * L := by
    rw [show (ρ x v.val:ℂ)*e x v - (ρ y v.val:ℂ)*e y v =
        ((ρ x v.val:ℂ)-ρ y v.val)*e y v + ρ x v.val*(e x v-e y v) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,he',mul_one,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (h.nn _ _)]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (h.nn _ _)
    unfold e
    rw [← sub_mul,norm_mul,ha,mul_one]
    exact hc v
  unfold mix
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => hdiff v).trans ?_)
  rw [sum_add_distrib,← sum_mul,h.mass_subtype,one_mul]
  exact add_le_add ht le_rfl

lemma mask_difference (h : Predictor n u γ V ρ w D) (ha : ∀ v, ‖α v‖ = 1)
    (hj : Patch U ((2:ℝ)^n) j) {x y : ZMod p} {ε L : ℝ}
    (he : 0 ≤ ε) (hγ : ‖centered γ (y-x)‖ ≤ ε) (hu : ‖centered U (y-x)‖ ≤ ε)
    (hl : 0 ≤ L) (hc : ‖centered U y - centered U x‖ ≤ ε → ∀ v : ↥V,
      ‖Gowers.e (C (arg U x v.val)) - Gowers.e (C (arg U y v.val))‖ ≤ L) :
    ‖mask U j ρ C α x - mask U j ρ C α y‖ ≤ 3*(2:ℝ)^n*ε + L := by
  obtain ⟨h₁,h₂⟩ := hj.stable.2.2.2 x y (centered U (y-x)) (center_delta U x y)
  have hw := h₁.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  let a := mix U ρ C α x
  let b := mix U ρ C α y
  have hx : ‖a‖ ≤ 1 := mix_norm h ha _
  have hy : ‖b‖ ≤ 1 := mix_norm h ha _
  change ‖(j x:ℂ)*a - (j y:ℂ)*b‖ ≤ _
  rw [show (j x:ℂ)*a - (j y:ℂ)*b = (j x-j y:ℂ)*b + j x*(a-b) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_sub_rev (j x:ℂ)]
  have ht := (mul_le_of_le_one_right (norm_nonneg ((j y:ℂ)-j x)) hy).trans hw
  rcases h₂ with hgood|hbad
  · have hg : ‖centered U y - centered U x‖ ≤ ε := hgood.symm ▸ hu
    have hb : ‖a-b‖ ≤ (2:ℝ)^n*ε+L := mix_difference h ha he hγ (hc hg)
    refine (add_le_add ht ((mul_le_of_le_one_left (norm_nonneg _) (hj.stable.2.2.1 x)).trans hb)).trans ?_
    linarith [mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity) he]
  have hh := hbad.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (add_le_add ht (mul_le_mul hh (norm_sub_le_of_le hx hy) (norm_nonneg _)
    (by positivity))).trans (by linarith)

#print axioms mask_difference
end Mask
end Cyclic.Orders.Flag
end
