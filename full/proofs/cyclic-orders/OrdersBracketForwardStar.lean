import OrdersBracketForwardDefs
import OrdersMomentsStar
import OrdersMomentsTolerance

/-! Apply exact cochain recovery simultaneously to all top coordinates.
The upper moments of the original vertex rows already give the Boolean
pairing, so the same rows go into the carry identity. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false
variable {k j a b L M d r : ℕ} {η : ℝ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

namespace ForwardII

omit [AddCommGroup H] in
lemma moment_bound {z : Params k H → Word k → Fin d → ℤ}
    (hz : ∀ c w i, |z c w i| ≤ (2:ℤ)^L) (u : Word k) (c : Params k H) (i : Fin d) :
    |(moment z u c i : ℝ)| ≤ Moments.volume k * (2:ℝ)^L := by
  rw [moment, Finset.sum_apply, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (w : Word k) :
      |(((if u ⊆ w then z c w else 0) i : ℤ) : ℝ)| ≤ (2:ℝ)^L := by
    split
    · exact_mod_cast hz c w i
    · simp
  refine (sum_le_sum (s := univ) fun w _ => hb w).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Moments.size_word]
  rfl

lemma moment_matches {z : Params k H → Word k → Fin d → ℤ} {f : H → Fin d → ℝ}
    {c : Params k H} (h : Moments.Good (moment z) j f c) :
    Moments.Matches j (z c) f c := by
  apply Moments.pair_low
  intro u hu
  rw [Moments.moment_cast,Moments.moment_face]
  have he : Moments.moment u (z c) = moment z u c := by
    rw [Moments.moment,Finset.sum_filter,moment]
  rw [he]
  exact (h u (le_trans hu (min_le_left _ _))).symm

lemma margin (hL : 2 ≤ L) (n : ℕ) : L + n ≤ L^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    have hh : 1 ≤ L^(n+1) := by omega
    have h := Nat.mul_le_mul_left (L^(n+1)) hL
    omega

def widen (k : ℕ) := 3*k + 2

lemma size_bound (k : ℕ) (hL : 2 ≤ L) :
    2 * (Moments.volume k * (Moments.volume k * (Moments.volume k * (2:ℝ)^L))) ≤
      (2:ℝ)^(L^widen k) := by
  have hm : L + (3*k+1) ≤ L^widen k := margin hL _
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
  unfold Moments.volume
  rw [pow_add,pow_succ,Nat.mul_comm 3 k,pow_mul]
  exact le_of_eq (by ring)


theorem recover_star [Fintype H] {z : Params k H → Word k → Fin d → ℤ}
    (hj : j ≤ k) (hL : 2 ≤ L) (hη : 0 ≤ η) (hs : Moments.Small k η)
    (hz : ∀ c w i, |z c w i| ≤ (2:ℤ)^L) (hl : Moments.Laws (moment z) j η) :
    ∃ v : Fin d → H → ℝ, (∀ i, IntegralLift (k-j) (L^widen k) (v i)) ∧
      pr (fun c => ¬∀ i, Star j (fun w => z c w i) (v i) c) ≤
        Moments.volume k * Moments.commonCost k * η := by
  have hv := Moments.volume_pos k
  obtain ⟨f,hf,hg⟩ := Moments.recover hη hl (by positivity : 0 ≤ Moments.volume k * (2:ℝ)^L)
    (fun u _ => moment_bound hz u) hs hj
  have hm : Moments.Primitive k (min j k) (Moments.volume k * (2:ℝ)^L) f := by
    rwa [min_eq_left hj]
  refine ⟨fun i x => f x i, IntegralLift.ofPrimitive hm (size_bound k hL),
    (pr_mono ?_).trans hg⟩
  exact fun _ hc hgood => hc (Star.ofMatches (moment_matches hgood))

lemma tolerance (hη : 0 ≤ η) (hs : η ≤ Moments.radius k) : Moments.Small k η := by
  have h := (Moments.tolerance (by positivity : 0 ≤ η / 4)
    (by linarith only [hs,hη] : η / 4 ≤ Moments.radius k)).1
  rwa [show 4*(η/4) = η by ring] at h

#print axioms moment_matches
#print axioms recover_star
end ForwardII
end Cyclic.Orders.Agreement
end
