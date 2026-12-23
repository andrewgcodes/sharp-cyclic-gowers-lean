import OrdersNetworkNearFourTV
import OrdersLowerNearFourMaskDefs

/-! A two-point perturbation gives quantitative translation control
by Pinsker. Testing the signed mass difference against any character
then gives the Fourier estimate with the same tolerance. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace MaskProof
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

private lemma avg_bool (f : Bool → ℝ) : (Law.unif Bool).avg f = (f true+f false)/2 := by
  simp [Law.avg,Law.unif];ring

lemma translation (Z : Law G) (v : G) (heps : 0 ≤ ε) (h :
    Z.cost ((Law.unif Bool).map (fun b => if b then v else 0)) ≤ ε^2/16) :
    (∑ x, |Z.mass (x+v)-Z.mass x|) ≤ ε := by
  let μ := Law.unif Bool
  let w : Bool → G := fun b => if b then v else 0
  let K := fun b => Z.map (fun x => x + w b)
  let r := μ.bind K
  have hr : Z.conv (μ.map w) = r := by
    apply Law.avg_ext
    intro f
    simp only [Law.avg_conv,Law.avg_map,r,Law.avg_bind,K]
    exact Law.avg_swap _ _ (fun x b => f (x+w b))
  have he : μ.IC K = Z.cost (μ.map w) := by
    have hk (b) : (K b).H = Z.H := Law.H_map_inj Z _ (add_left_injective _)
    rw [Law.IC,Law.cost,hr]
    simp only [hk,Law.avg_const,r]
  rw [show (fun b : Bool => if b then v else (0:G)) = w from rfl,← he,Law.IC_KL,avg_bool] at h
  have hs (b) : sublaw (K b) r :=
    fun x hx => (μ.bind_support K _).mpr ⟨b,Law.unif_positive b,hx⟩
  let a := fun b => ∑ x, |(K b).mass x - r.mass x|
  have hp (b) : a b ^ 2 ≤ 4 * (K b).KL r := pinsker (hs b)
  have hd : a false + a true ≤ ε := by
    change ((K true).KL r + (K false).KL r)/2 ≤ ε^2/16 at h
    by_contra! hfail
    nlinarith only [hp true,hp false,h,sq_nonneg (a false - a true),pow_lt_pow_left₀ hfail heps (by decide : (2:ℕ) ≠ 0)]
  have ht (x : G) : (K true).mass (x+v) = Z.mass x := by
    simp [K,w,Law.mass_map]
  have hf : K false = Z := by simp [K,w]
  apply le_trans _ hd
  unfold a
  rw [← sum_add_distrib,← Equiv.sum_comp (Equiv.addRight v)
    (fun y => |(K false).mass y - r.mass y| + |(K true).mass y - r.mass y|)]
  apply sum_le_sum
  intro x _
  change _ ≤ |(K false).mass (x+v) - r.mass (x+v)| + |(K true).mass (x+v) - r.mass (x+v)|
  rw [ht,hf,abs_sub_comm (Z.mass x) (r.mass _)]
  exact abs_sub_le _ _ _

theorem fourier_shift (Z : Law G) (w : G) (y : Fourier.Char G) :
    ‖y w - 1‖ * ‖∑ z, (Z.mass z:ℂ) * y z‖ ≤ ∑ z, |Z.mass (z+w) - Z.mass z| := by
  have he : (y w - 1) * (∑ z, (Z.mass z:ℂ) * y z) =
      ∑ z, ((Z.mass z - Z.mass (z+w):ℝ):ℂ) * y (z+w) := by
    have ht := Equiv.sum_comp (Equiv.addRight w) (fun z => (Z.mass z:ℂ) * y z)
    change (∑ z, (Z.mass (z+w):ℂ) * y (z+w)) = _ at ht
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,ht,one_mul]
    rw [mul_sum]
    refine congrArg (· - _) (sum_congr rfl fun z _ => ?_)
    rw [AddChar.map_add_eq_mul]
    ring
  rw [← norm_mul,he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

#print axioms translation
#print axioms fourier_shift
end MaskProof
end Cyclic.Orders.NearFour
end
