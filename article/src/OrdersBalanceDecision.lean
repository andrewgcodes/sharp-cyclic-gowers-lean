import OrdersBalanceBranch
import OrdersBalanceWeak
import OrdersCoordPrimeTest
import OrdersGowersRegularScale
import OrdersHaar

/-! Either the approximation has small uniformity norm, when
qualitative inversion applies to the residual, or one projected
readout certifies a correlation or decreases the squared error. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Regular MeasureTheory
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {δ η ρ : ℝ} {D s n P : ℕ} {T : Finset (Entry s)}

lemma large_case (A : Entry s) (hA : Distributed A.model) (he : 0 < η)
    (hl : ρ ≤ η) {b : ℝ} (hb : 8*η ≤ b)
    (h : A.model.Capture A.readout D b) : Generic A δ η ρ D := by
  obtain ⟨Ψ,Z,hZ,hu,hp,hproj⟩ := h.source A.unit (by linarith) A.step
  let Φ : A.model.Readout := ⟨fun y => A.readout y * conj (Ψ y),
    A.readout.continuous.mul (Complex.continuous_conj.comp Ψ.continuous)⟩
  let B : Entry s := ⟨A.dim,A.model,A.step,Ψ,hu⟩
  obtain ⟨L,Q,hL⟩ := hA Φ η he
  refine ⟨L,{Z},{B},Q,by simpa [Covered] using hZ,?_⟩
  intro p _ hprime ht g hg f _ _
  have hpair : ‖correlation (A.term g) (B.term g) - A.model.pairing A.readout Ψ‖ ≤ η :=
    hL p hprime ht g hg
  by_cases hwin : η ≤ ‖correlation f (B.term g)‖
  · obtain ⟨v,hv,heq⟩ := hproj _ g.polynomial
    refine Or.inl ⟨by simpa [Covered] using hZ,Z,mem_singleton_self _,v,hv,?_⟩
    simp only [heq]
    exact hwin
  refine Or.inr ⟨B,mem_singleton_self _,g,?_⟩
  have eq : correlation (f-A.term g) (B.term g) = correlation f (B.term g) -
      correlation (A.term g) (B.term g) := by
    simp only [correlation,Pi.sub_apply,sub_mul,expect_sub_distrib]
  rw [eq,norm_sub_rev]
  rw [norm_sub_rev] at hpair
  linarith [norm_sub_norm_le (A.model.pairing A.readout Ψ) (correlation (A.term g) (B.term g)),
    norm_sub_norm_le (correlation (A.term g) (B.term g)) (correlation f (B.term g))]

lemma generic (hs : 2 ≤ s) (A : Entry s) (hA : Distributed A.model)
    (hC : Counts A.model s) (he : 0 < η) (hl : ρ ≤ η)
    (hB : Boost (eps n) ρ T P) {b : ℝ} (hb : 8*η ≤ b)
    (ha : HaarAt (s-1) (index s n) D b) :
    Generic A (eps n) η ρ D := by
  have hd := eps_pos n
  by_cases h : (eps n/4)^(2^s) ≤ ‖A.model.meanCube s A.readout‖
  · apply large_case A hA he hl hb
    apply ha A.model A.step A.readout A.unit
    rwa [show s-1+1=s by omega,index_eq]
  obtain ⟨L,Q,hL⟩ := hC A.readout ((eps n/4)^(2^s)) (by positivity)
  refine ⟨L,∅,T,max Q P,by simp [Covered],?_⟩
  intro p _ hprime ht g hg f hf hu
  obtain ⟨htQ,htP⟩ := max_le_iff.mp ht
  refine Or.inr (hB p hprime htP f _ hf (A.bound g) hu ?_)
  have hdif := (norm_sub_norm_le _ _).trans (hL p hprime htQ g hg)
  rw [empirical_pow] at hdif
  by_contra! hlarge
  have hpow := pow_le_pow_left₀ (by positivity) hlarge (2^s)
  have h2 : 2*(eps n/4)^(2^s) ≤ (eps n/2)^(2^s) := by
    rw [show eps n/2 = 2*(eps n/4) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by positivity)) (by positivity)
  change (eps n/2)^(2^s) ≤ Gowers.U s (pull A.model g.rep A.readout)^(2^s) at hpow
  linarith

#print axioms generic
end Cyclic.Orders.Nil.Balance
end
