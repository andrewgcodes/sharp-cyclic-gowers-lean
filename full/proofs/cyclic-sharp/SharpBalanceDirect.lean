import SharpBalanceDecision
import SharpDenomBalance
import SharpNetworkCounts
import SharpHaar

/-! Direct prime transfer. The weak inverse theorem is used solely
for a finite list of possible updates. Its dimension exponent does
not enter the output. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset Regular
open scoped Classical
set_option autoImplicit false

theorem weak : Weak := weak_of_finite (fun d => finite_models d 2)

theorem direct_prime (hD : ∀ d (G : Model d), Distributed G) (hr : Reduction) :
    Transfer.FinitePrime := by
  obtain ⟨C,H⟩ := haar_tests
  refine ⟨4*C+1,?_⟩
  intro n hn
  let δ := eps n
  let D := C*(n+2)^2
  let η := eps (C*(n+2))/4
  have hd : 0 < δ := by unfold δ eps;positivity
  have hu : δ ≤ 1 := by
    simpa [δ,eps] using (Transfer.eps_mono (show 0 ≤ n from Nat.zero_le _))
  have he : 0 < η := by unfold η eps;positivity
  obtain ⟨ρ,T,hρ,hl,hb⟩ := boost weak hd hu he
  have hg (A : Entry) : Generic A δ η ρ D := by
    apply generic_step A (hD _ _) (counts hD _) hd he hb hl
    intro h
    rw [show δ/4 = eps (n+2) by unfold δ eps;rw [pow_add,div_div];norm_num] at h
    obtain ⟨Ψ,hu,hc,hp⟩ := H (n+2) (by omega) A.model A.readout A.unit h
    exact ⟨Ψ,hu,hc,le_trans (by unfold η;linarith) hp⟩
  obtain ⟨S,P,hS,hp⟩ := iterate hρ (step_of_generic hr hg)
  refine ⟨S,P,fun x hx => (hS x hx).mono ?_,?_⟩
  · unfold D
    apply le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+2 ≤ 2*n by omega) 2))
    nlinarith only [Nat.zero_le (n^2)]
  intro p _ hpr ht f hf h4
  obtain ⟨s,hs,u,hpol,hc⟩ := hp p hpr ht f hf h4
  have hη : η = eps (C*(n+2)+2) := by unfold η eps;rw [pow_add,div_div];norm_num
  rw [hη] at hc
  exact ⟨s,hs,u,hpol,(Transfer.eps_mono (by nlinarith)).trans hc⟩

#print axioms direct_prime
end Cyclic.Sharp.Balance
end
