import OrdersPartnersExactFourIntegrateReturn
import OrdersControlExactFour
import OrdersNearFourBlockAPI

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Integration
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)
open ProductKernel (eps_antitone shift_bits)
open Control.Period (phase_norm)
variable {p d r L M n a : ℕ}
variable {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℤ}

lemma log_diff {u v R : ℝ} (hu : 0 < u) (hv : 0 < v) (hR : 0 ≤ R)
    (h : |Real.log u - Real.log v| ≤ R) : |u-v| ≤ (u+v)*R := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : Real.log x - Real.log y ≤ R) :
      x-y ≤ (x+y)*R := by
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hx.le
    rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left hh hx.le,mul_nonneg hy.le hR]
  rw [abs_sub_le_iff]
  refine ⟨aux hu hv ((le_abs_self _).trans h),?_⟩
  rw [add_comm u v]
  exact aux hv hu ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans h))

variable [NeZero p] {F : ZMod p → ℂ} {w : ZMod p → ℝ}

def blur (w : ZMod p → ℝ) (F : ZMod p → ℂ) (x : ZMod p) :=
  𝔼 y, (w (y-x):ℂ) * conj (F y)

lemma mean_shift (hw : Kernel U n L w) (x : ZMod p) : (𝔼 y, w (y-x)) = 1 := by
  refine Eq.trans ?_ hw.mean
  exact Fintype.expect_equiv (Equiv.subRight x) _ _ (fun _ => rfl)

lemma blur_bdd (hw : Kernel U n L w) (hF : Bdd F) : Bdd (blur w F) := by
  intro x
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  refine le_trans ?_ (mean_shift hw x).le
  apply expect_le_expect
  intro y _
  rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos _)]
  exact mul_le_of_le_one_right (hw.pos _).le (hF _)

lemma blur_lip (hw : Kernel U n L w) (hF : Bdd F) {x y : ZMod p} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : Bohr U δ (y-x)) :
    ‖blur w F y - blur w F x‖ ≤ 2 * (2^L * δ) := by
  rw [blur,blur,← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  calc
    _ ≤ 𝔼 z, (w (z-x) + w (z-y))*(2^L*δ) := by
      apply expect_le_expect
      intro z _
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_conj,
        Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (abs_nonneg _) (hF _)).trans
      rw [abs_sub_comm]
      have h := hw.logLip hδ (z-y) (y-x) hz
      rw [show z-y+(y-x) = z-x by abel] at h
      exact log_diff (hw.pos _) (hw.pos _) (by positivity) h
    _ = _ := by
      rw [← expect_mul,expect_add_distrib,mean_shift hw,mean_shift hw,one_add_one_eq_two]

lemma wrapped_center {x y : ZMod p} {t : ℝ}
    (he : ∃ z : ℤ, center y - center x - t = (z:ℝ)) : |center (y-x)| ≤ |t| := by
  by_cases ht : |t| < 1/2
  · have hz : ((center y - center x - t:ℝ) : UnitAddCircle) = 0 := by
      obtain ⟨z,hz⟩ := he
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by rw [zsmul_eq_mul,mul_one,hz]⟩
    rw [AddCircle.coe_sub,AddCircle.coe_sub,center_circle,center_circle,← map_sub,sub_eq_zero] at hz
    rw [center_unique hz ht]
  exact (center_bound _).trans (le_of_not_gt ht)

def modulate (κ : ZMod p) (g : ZMod p → ℂ) (x : ZMod p) := g x * conj (chi κ x)

lemma modulate_bdd (κ : ZMod p) (hF : Bdd F) : Bdd (modulate κ F) := by
  intro x
  rw [modulate,norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact hF _

lemma product_lip {p q u v : ℂ} (hp : ‖p‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖p*u-q*v‖ ≤ ‖u-v‖ + ‖p-q‖ := by
  rw [show p*u-q*v = p*(u-v)+(p-q)*v by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hp)
    (mul_le_of_le_one_right (norm_nonneg _) hv)

def stack (κ : ZMod p) (U : Fin d → ZMod p) : Fin (d+1) → ZMod p := Fin.cons κ U

lemma stable_weight (hw : Kernel U n L w) (hF : Bdd F) (κ : ZMod p)
    {g : ZMod p → ℂ} {B : ℝ} (hs : Stable B (CenterGuard.tuple (stack κ U)) g) :
    Stable (B+2*2^L+8) (CenterGuard.tuple (stack κ U))
      (fun x => g x * modulate κ (blur w F) x) := by
  have hle : B ≤ B+2*2^L+8 := by linarith [show (0:ℝ) ≤ 2^L by positivity]
  have hm := modulate_bdd κ (blur_bdd hw hF)
  refine ⟨hs.1,fun x => (hs.2.1 x).trans hle,fun x => ?_,?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ (hs.2.2.1 x) (norm_nonneg _) (hm _)
  intro x y z hz
  obtain ⟨hg,he⟩ := hs.2.2.2 x y z hz
  have hd (i) : |center (stack κ U i * (y-x))| ≤ ‖z‖ := by
    rw [mul_sub]
    exact (wrapped_center (x := stack κ U i*x) (y := stack κ U i*y) (t := z i)
      (hz i)).trans (Coord.abs_coord_le _ _)
  have hu : Bohr U ‖z‖ (y-x) := fun i => by simpa only [stack,Fin.cons_succ] using hd i.succ
  have hc : |center (κ*(y-x))| ≤ ‖z‖ := by simpa only [stack,Fin.cons_zero] using hd 0
  have hl : ‖conj (chi κ y) - conj (chi κ x)‖ ≤ 8*‖z‖ := by
    rw [← map_sub,Complex.norm_conj,show chi κ y - chi κ x =
      chi κ x * (chi κ (y-x) - 1) by rw [mul_sub,← chi_add,add_sub_cancel,mul_one],
      norm_mul,norm_chi,one_mul]
    exact (chi_center_le _ _).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  constructor
  · apply (product_lip (hs.2.2.1 y) (hm x)).trans
    have hx : ‖conj (chi κ x)‖ ≤ 1 := by simp
    have h := product_lip (u := conj (chi κ y)) (q := blur w F x) (blur_bdd hw hF y) hx
    unfold modulate
    linarith only [h,hl,blur_lip hw hF (norm_nonneg _) hu,hg]
  · refine he.imp_right (fun h => ?_)
    rw [norm_mul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (hm x)).trans h).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

#print axioms stable_weight

end Cyclic.Orders.NearFour.Exact.Integration
end
