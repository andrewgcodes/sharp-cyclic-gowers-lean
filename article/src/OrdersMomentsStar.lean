import OrdersMomentsHierarchy
import OrdersMomentsCircle
import OrdersMomentsPower
import OrdersGowersBoolean

/-! At and above the next to highest order the primitive is integer valued.
At the boundary just the highest alternating coefficient needs replacing. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e L M : ℕ} {H : Type} [AddCommGroup H]

lemma Star.ofMatches {w : Word k → Fin d → ℤ} {v : H → Fin d → ℝ} {c : Params k H}
    (h : Moments.Matches e w v c) (j : Fin d) :
    Star e (fun t => w t j) (fun x => v x j) c := fun R hr => Moments.matches_eval h R hr j

lemma IntegralLift.ofPrimitive {v : H → Fin d → ℝ} {B : ℝ}
    (h : Moments.Primitive k (min e k) B v)
    (hb : 2 * (Moments.volume k * (Moments.volume k * B)) ≤ (2:ℝ)^L) (j : Fin d) :
    IntegralLift (k-e) L (fun x => v x j) := by
  refine ⟨fun x => (h.size x j).trans hb,fun he => congrFun (h.origin (by omega)) j,?_⟩
  have hi := h.integral
  rw [show k - min e k = k-e by omega] at hi
  intro c
  obtain ⟨z,hz⟩ := hi c
  rw [Moments.diff,Moments.signed_full,alt] at hz
  exact ⟨z j,by simpa only [alt,Finset.sum_apply,Pi.smul_apply,Moments.castRow] using congrFun hz j⟩

lemma Star.exact {w : Word k → ℤ} {v : H → ℝ} {c : Params k H}
    (h : Star e w v c) (hk : k ≤ e) (g : H → ℝ) :
    (∑ t, (w t : ℝ) * g (slot t c)) = alt (fun t => v (slot t c) * g (slot t c)) := by
  apply h (fun t => g (slot t c))
  apply Completion.low_iff.mpr
  intro u hu
  have hu' : u.card ≤ k := by simpa using card_le_univ u
  omega

lemma Star.highest {w : Word k → ℤ} {v : H → ℝ} {c : Params k H}
    (h : Star e w v c) (hk : k = e+1) (g : H → ℝ) :
    (∑ t, (w t : ℝ) * g (slot t c)) - alt (fun t => v (slot t c) * g (slot t c)) =
    ((w ∅ : ℝ) - v c.2) * alt (fun t => g (slot t c)) := by
  subst k
  let p := fun t => g (slot t c)
  let r := fun t : Word (e+1) => if t = ∅ then alt p else (0:ℝ)
  have hr : alt r = alt p := by simp [alt,r,smul_ite]
  have ht : low (e+1) (fun t => p t - r t) := by
    rw [Completion.low_self]
    simp only [alt,smul_sub,sum_sub_distrib] at hr ⊢
    exact sub_eq_zero.mpr hr.symm
  have h₁ : (∑ t, (w t : ℝ) * r t) = (w ∅ : ℝ) * alt p := by simp [r,mul_ite]
  have h₂ : alt (fun t => v (slot t c) * r t) = v c.2 * alt p := by
    simp [alt,r,mul_ite,smul_ite,Moments.slot_eq]
  have h₃ := h _ ht
  simp only [mul_sub,alt,smul_sub,sum_sub_distrib] at h₃
  change (∑ t, (w t : ℝ) * p t) - (∑ t, (w t : ℝ) * r t) =
    alt (fun t => v (slot t c) * p t) - alt (fun t => v (slot t c) * r t) at h₃
  rw [h₁,h₂] at h₃
  rw [sub_mul]
  unfold p at h₃
  linarith only [h₃]

namespace Reduce
lemma one_top {w : Word k → ℤ} {v g : H → ℝ} {c : Params k H}
    (h : Star e w v c) (hke : k ≤ e+1) (hv : IntegralLift (k-e) L v)
    (hw : ∀ t, |w t| ≤ (2:ℤ)^L) {D U : Finset (H → ℝ)}
    (hc : Controls e L M U D) (hL : e+2 ≤ L) (hg : g ∈ U) :
    N (e-1) (L+1+M) D (points c)
      ((∑ t, (w t : ℝ) * g (slot t c)) - alt (fun t => v (slot t c) * g (slot t c))) := by
  by_cases hk : k ≤ e
  · rw [h.exact hk,sub_self]
    exact N.zero
  have he : k = e+1 := by omega
  subst k
  rw [h.highest rfl]
  obtain ⟨z,hz,hb⟩ := hv.isInteger (by omega) c.2
  rw [hz,← Int.cast_sub]
  exact (hc.on_points hL hg c).zsmul ((abs_sub _ _).trans (by
    rw [pow_succ,mul_two]
    exact add_le_add (hw _) hb))

end Reduce
#print axioms Star.highest
#print axioms Reduce.one_top
end Cyclic.Orders.Agreement
end
