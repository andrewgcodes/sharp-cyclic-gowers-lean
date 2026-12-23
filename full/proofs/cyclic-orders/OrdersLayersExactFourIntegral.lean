import OrdersLayersExactFourTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Identification with the integral defining the homogeneous cubic,
including the full directional Taylor polynomial and its derivative. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open intervalIntegral
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℝ V] {T : Form V}

private lemma quadratic_integral (a b c : ℝ) :
    (∫ t : ℝ in (0:ℝ)..1, a + t*b + t^2*c) = a + b/2 + c/3 := by
  rw [integral_add ((by fun_prop : Continuous (fun t : ℝ => a + t*b)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => t^2*c)).intervalIntegrable _ _),
    integral_add (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t : ℝ => t*b)).intervalIntegrable _ _),
    integral_const, integral_mul_const,integral_mul_const,integral_id,integral_pow]
  norm_num
  ring

theorem phase_integral (symm : ∀ u v w, T u v w = T u w v) (z p : V) :
    phase T (z,p) = (1/2:ℝ) * ∫ t : ℝ in (0:ℝ)..1,
      T p (z+(t-1) • p) (z+(t-1) • p) := by
  have he (t : ℝ) : T p (z+(t-1) • p) (z+(t-1) • p) =
      (T p z z - 2*T p p z + T p p p) + t * (2*T p p z - 2*T p p p) + t^2 * T p p p := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [symm p z p]
    ring
  simp only [he,quadratic_integral,phase,eval]
  ring

theorem homogeneous (T : Form V) (x : V × V) (t : ℝ) :
    phase T (t • x) = t^3 * phase T x := by
  simp only [phase,eval,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem translate (symm : ∀ u v w, T u v w = T u w v) (l : V) (x : V × V) (t : ℝ) :
    phase T (x + (t • l,t • l)) =
      phase T x + t * first T l x + t^2 * second T l x + t^3 * (T l l l / 6) := by
  have h := taylor symm (t • l) x
  rw [change,sub_eq_iff_eq_add] at h
  rw [h]
  simp only [first,second,skew,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem derivative (symm : ∀ u v w, T u v w = T u w v) (l : V) (x : V × V) :
    HasDerivAt (fun t : ℝ => phase T (x + (t • l,t • l))) (first T l x) 0 := by
  simp only [translate symm]
  have ht := hasDerivAt_id' (0:ℝ)
  have h₁ := (ht.mul_const (first T l x)).const_add (phase T x)
  have h₂ := (ht.pow 2).mul_const (second T l x)
  have h₃ := (ht.pow 3).mul_const (T l l l / 6)
  simpa using! (h₁.add h₂).add h₃

#print axioms phase_integral
#print axioms homogeneous
#print axioms derivative
end Cyclic.Orders.NearFour.Exact.Cubic
end
