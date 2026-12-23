import OrdersNetworkExactFourReturnDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing


def response (w : ZMod p → ℝ) (g : ZMod p → ℂ) (x ξ : ZMod p) : ℂ :=
  𝔼 y, (w y:ℂ) * (chi ξ y * conj (g (x+y)))

lemma response_good (hw : Kernel γ n L w) (hn : 4 ≤ n)
    {g : ZMod p → ℂ} (hg : Bdd g) {x ξ : ZMod p} (hx : ‖g x‖ = 1)
    (he : ∀ y, Bohr γ (eps n) y → ‖g (x+y) - g x * chi ξ y‖ ≤ 1/10) :
    1/2 ≤ ‖response w g x ξ‖ := by
  have h (y : ZMod p) :
      ‖(w y:ℂ) * (chi ξ y * conj (g (x+y))) - (w y:ℂ) * conj (g x)‖ ≤
        w y * (1/10) + (if Bohr γ (eps n) y then 0 else w y)*2 := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.pos y).le]
    split
    next hy =>
      have eq : chi ξ y * conj (g (x+y)) - conj (g x) =
          chi ξ y * conj (g (x+y)-g x * chi ξ y) := by
        rw [map_sub,map_mul,mul_sub,mul_left_comm (chi ξ y) (conj (g x)),chi_conj,mul_one]
      rw [eq,norm_mul,norm_chi,one_mul,Complex.norm_conj,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (he y hy) (hw.pos y).le
    next =>
      have ht := norm_sub_le (chi ξ y * conj (g (x+y))) (conj (g x))
      rw [norm_mul,norm_chi,one_mul,Complex.norm_conj,Complex.norm_conj,hx] at ht
      apply le_trans (mul_le_mul_of_nonneg_left (ht.trans
        (by linarith [hg (x+y)] : ‖g (x+y)‖+1 ≤ 2)) (hw.pos y).le)
      linarith [hw.pos y]
  have hdiff : ‖response w g x ξ - conj (g x)‖ ≤ 1/10 + eps n * 2 := by
    have hc : conj (g x) = 𝔼 y, (w y:ℂ) * conj (g x) := by
      rw [← expect_mul,← Complex.ofReal_expect,hw.mean,Complex.ofReal_one,one_mul]
    rw [hc,response,← expect_sub_distrib]
    refine (RCLike.norm_expect_le (K:=ℂ)).trans ((expect_le_expect fun y _ => h y).trans ?_)
    rw [expect_add_distrib,← expect_mul,← expect_mul,hw.mean,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw.leakage (by norm_num))
  have h₀ : eps n ≤ 1/16 := (eps_le hn).trans (by norm_num [eps])
  have htri := norm_le_norm_sub_add (conj (g x)) (response w g x ξ)
  rw [Complex.norm_conj,hx,norm_sub_rev] at htri
  linarith

lemma shifted_hat (f : ZMod p → ℂ) (x ξ : ZMod p) :
    hat (fun b => f (x+b)) ξ = hat f ξ * chi ξ x := by
  rw [hat,hat,expect_mul]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun b => ?_
  change f (x+b)*conj (chi ξ b) = f (x+b)*conj (chi ξ (x+b))*chi ξ x
  rw [chi_add,map_mul]
  linear_combination -(f (x+b)*conj (chi ξ b)) * chi_conj ξ x

def trial (w : ZMod p → ℝ) (f g : ZMod p → ℂ) (x b : ZMod p) :=
  𝔼 y, (w y:ℂ) * (f (x+y+b) * conj (g (x+y)))

lemma trial_hat (w : ZMod p → ℝ) (f g : ZMod p → ℂ) (x ξ : ZMod p) :
    hat (trial w f g x) ξ = hat f ξ * chi ξ x * response w g x ξ := by
  rw [response,mul_expect,hat]
  simp only [trial,expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  calc _ = (w y:ℂ)* (hat (fun b => f (x+y+b)) ξ * conj (g (x+y))) := by
            rw [hat,expect_mul,mul_expect]
            exact expect_congr rfl fun _ _ => by ring
       _ = _ := by rw [shifted_hat,chi_add];ring

#print axioms response_good
#print axioms trial_hat
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
