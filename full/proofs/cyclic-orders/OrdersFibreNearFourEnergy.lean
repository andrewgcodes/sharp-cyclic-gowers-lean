import OrdersFibreNearFourEnergySize
import OrdersFibreNearFourEnergyUniform

/-! From a simultaneous almost-everywhere restriction per label
to one common family of pairwise differences for popular labels. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open Cube (len)
open Energy

set_option maxHeartbeats 800000 in
theorem amplify : Amplify := by
  refine ⟨1/16384,by norm_num,by norm_num,5,by decide,fun a _ => ⟨4*a+17,by omega,?_⟩⟩
  intro n hn G I _ _ _ hG S D hS hsum hD hsize p F B hp he
  let R := fun i (y : Fourier.Char G) => ∀ w, B i w → ‖y w - 1‖ ≤ eps (5*n)
  have hp' : 0 < p.probability F := lt_of_lt_of_le (by unfold eps; positivity) hp
  have hh (i : I) (hi : F i) : (1-1/16384) * len D ≤ len (@Finset.filter _ (R i) (Classical.decPred _) D) := by
    simpa only [R,len] using! he i hi
  obtain ⟨U,hU,hcard,hgood⟩ := prune hp' hh
  have hs : len (S+S) ≤ (2:ℝ)^n * len S := by unfold len; exact_mod_cast hsum
  have hu : len S ≤ (2:ℝ)^(a*n+1) * len U := by
    have ht : len S ≤ (2:ℝ)^(a*n)*len D := by unfold len; exact_mod_cast hsize
    rw [pow_succ,mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  obtain ⟨A,ha,ho,T,hT,hbig,hpair⟩ := transfer_piece hn hS hs (hU.trans hD) hu
  obtain ⟨F',hf,hp'',hclose⟩ := simultaneous hn hG ho p F B (fun x hx => hgood x (ha hx))
  refine ⟨T,hT,hbig,F',hf,?_,?_⟩
  · have hle : a*n+1 ≤ (4*a+17)*n := by nlinarith
    apply le_trans _ hp''
    apply le_trans _ (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2))
    rw [eps,eps,← div_mul_eq_div_div,← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
  · intro i hi x hx y hy w hw
    obtain ⟨u,hu,v,hv,hev⟩ := hpair x hx y hy
    rw [hev]
    exact hclose i hi u hu v hv w hw

#print Amplify
#print axioms amplify
end Cyclic.Orders.NearFour
end
