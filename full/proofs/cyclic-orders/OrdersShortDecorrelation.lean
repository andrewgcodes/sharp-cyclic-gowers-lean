import OrdersShortTilt
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The second derivative at zero of log moment generating functions
gives a variance inequality. Applying the parallelogram identity then
gives the gap for two arbitrary centered real probes. -/
noncomputable section
namespace Cyclic.Orders
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

namespace Scalar
open Filter Topology

def moment (ν : Law Ω) (f : Ω → ℝ) (t : ℝ) : ℝ :=
  partition ν (fun x => t * f x)

def first (ν : Law Ω) (f : Ω → ℝ) (t : ℝ) : ℝ :=
  ν.avg (fun x => Real.exp (t * f x) * f x)

def logMoment (ν : Law Ω) (f : Ω → ℝ) (t : ℝ) := Real.log (moment ν f t)

lemma moment_deriv (ν : Law Ω) (f : Ω → ℝ) (t : ℝ) :
    HasDerivAt (moment ν f) (first ν f t) t := by
  unfold moment partition first Law.avg
  apply HasDerivAt.fun_sum
  intro x _
  simpa only [one_mul] using ((((hasDerivAt_id' t).mul_const (f x)).exp).const_mul (ν.mass x))

lemma first_deriv (ν : Law Ω) (f : Ω → ℝ) :
    HasDerivAt (first ν f) (ν.avg (fun x => (f x)^2)) 0 := by
  unfold first Law.avg
  apply HasDerivAt.fun_sum
  intro x _
  simpa only [one_mul,zero_mul,Real.exp_zero,sq] using
    (((((hasDerivAt_id' (0:ℝ)).mul_const (f x)).exp).mul_const (f x)).const_mul (ν.mass x))

lemma log_deriv (ν : Law Ω) (f : Ω → ℝ) (t : ℝ) :
    HasDerivAt (logMoment ν f) (first ν f t / moment ν f t) t :=
  (moment_deriv ν f t).log (partition_pos _ _).ne'

lemma log_second (ν : Law Ω) (f : Ω → ℝ) (hf : ν.avg f = 0) :
    HasDerivAt (deriv (logMoment ν f)) (ν.avg (fun x => (f x)^2)) 0 := by
  have hm : moment ν f 0 = 1 := by simp [moment,partition]
  have h₁ : first ν f 0 = 0 := by simp [first,hf]
  have he : deriv (logMoment ν f) = first ν f / moment ν f :=
    funext fun x => (log_deriv ν f x).deriv
  rw [he]
  simpa only [hm,h₁,mul_one,zero_mul,sub_zero,one_pow,div_one] using
    (first_deriv ν f).div (moment_deriv ν f 0) (by rw [hm]; exact one_ne_zero)

lemma peak_second {f : ℝ → ℝ} (h : ∀ t, f t ≤ f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  have hm : IsLocalMax f 0 := Eventually.of_forall h
  by_contra! hpos
  have hn := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [show ∀ᶠ x in 𝓝 0, f 0 ≤ f x from hn] with x hx
    exact (h x).antisymm hx
  have ht := he.deriv.deriv_eq
  simp only [deriv_const'] at ht
  exact hpos.ne' ht

theorem moment_compare (ν : Law Ω) (f g u : Ω → ℝ) (hf : ν.avg f = 0) (hg : ν.avg g = 0)
    (hu : ν.avg u = 0) (h : ∀ t, logMoment ν u t ≤ α * (logMoment ν f t + logMoment ν g t)) :
    ν.avg (fun x => (u x)^2) ≤ α * (ν.avg (fun x => (f x)^2) + ν.avg (fun x => (g x)^2)) := by
  let L := fun t => logMoment ν u t - α * (logMoment ν f t + logMoment ν g t)
  have he (t) : HasDerivAt L (deriv (logMoment ν u) t -
      α * (deriv (logMoment ν f) t + deriv (logMoment ν g) t)) t :=
    (log_deriv ν u t).differentiableAt.hasDerivAt.sub
      (((log_deriv ν f t).differentiableAt.hasDerivAt.add
        (log_deriv ν g t).differentiableAt.hasDerivAt).const_mul α)
  have hmax (t) : L t ≤ L 0 := by
    have h0 : L 0 = 0 := by simp [L,logMoment,moment,partition]
    rw [h0]
    exact sub_nonpos.mpr (h t)
  have hp := peak_second hmax (he 0).continuousAt
  have hd : deriv L = fun t => deriv (logMoment ν u) t -
      α * (deriv (logMoment ν f) t + deriv (logMoment ν g) t) := funext fun t => (he t).deriv
  have h₂ := ((log_second ν u hu).sub (((log_second ν f hf).add
    (log_second ν g hg)).const_mul α)).deriv
  rw [hd] at hp
  exact sub_nonpos.mp (h₂.symm.trans_le hp)

theorem variance_sum (h : Contract ν X α) (ha : 0 < α) {i j : Fin m} (hij : i ≠ j)
    (f g : H → ℝ) (hf : ν.avg (fun ω => f (X i ω)) = 0) (hg : ν.avg (fun ω => g (X j ω)) = 0) :
    ν.avg (fun ω => (f (X i ω)+g (X j ω))^2) ≤
      α⁻¹ * (ν.avg (fun ω => f (X i ω)^2) + ν.avg (fun ω => g (X j ω)^2)) := by
  let u := fun ω => α * (f (X i ω)+g (X j ω))
  have hu : ν.avg u = 0 := by unfold u; rw [Law.avg_smul,Law.avg_add,hf,hg]; ring
  have hc (t) : logMoment ν u t ≤ α * (logMoment ν (fun ω => f (X i ω)) t +
      logMoment ν (fun ω => g (X j ω)) t) := by
    have he : (fun x => t * u x) =
        (fun x => α * (t*f (X i x)+t*g (X j x))) := by funext x; unfold u; ring
    unfold logMoment moment
    rw [he]
    exact contract_exp h ha.le hij (fun x => t*f x) (fun x => t*g x)
  have hv := moment_compare ν _ _ _ hf hg hu hc
  simp only [u,mul_pow,Law.avg_smul,sq α,mul_assoc α α] at hv
  rw [le_inv_mul_iff₀ ha]
  exact le_of_mul_le_mul_left hv ha

end Scalar

theorem Contract.decorrelate (h : Contract ν X α) (ha : 1/2 < α) (_hb : α < 1)
    {i j : Fin m} (hij : i ≠ j) (f g : H → ℝ)
    (hf : ν.avg (fun ω => f (X i ω)) = 0) (hg : ν.avg (fun ω => g (X j ω)) = 0) :
    (1-(α⁻¹-1)) * (ν.avg (fun ω => f (X i ω)^2) + ν.avg (fun ω => g (X j ω)^2)) ≤
      ν.avg (fun ω => (f (X i ω)-g (X j ω))^2) := by
  have hp := Scalar.variance_sum h (by linarith : 0 < α) hij f g hf hg
  have he : ν.avg (fun ω => (f (X i ω)-g (X j ω))^2) =
      2 * (ν.avg (fun ω => f (X i ω)^2) + ν.avg (fun ω => g (X j ω)^2)) -
        ν.avg (fun ω => (f (X i ω)+g (X j ω))^2) := by
    rw [← Law.avg_add,← Law.avg_smul,← Law.avg_sub]
    exact ν.avg_congr fun ω _ => by ring
  rw [he]
  linarith only [hp]

#print axioms Scalar.moment_compare
#print axioms Contract.decorrelate
end Cyclic.Orders
end
