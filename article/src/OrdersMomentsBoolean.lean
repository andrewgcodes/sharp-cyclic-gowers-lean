import OrdersMomentsWeights

/-! Upper moment agreement implies equality of the two evaluations on the
whole Boolean polynomial space simultaneously. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k e m : ℕ} {H J : Type} [AddCommGroup H]

lemma pair_moment (d : Word k → ℝ) (p : Word k → J → ℝ) :
    (∑ t, (∑ u ∈ t.powerset, d u) • p t) = ∑ u, d u • moment u p := by
  simp only [moment,Finset.sum_smul,Finset.smul_sum,sum_filter]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have he : t.powerset = univ.filter (fun u => u ⊆ t) := by ext; simp
  rw [he,sum_filter]
  simp only [smul_ite,smul_zero]

lemma pair_low {p q : Word k → J → ℝ} (h : ∀ u, u.card ≤ min e k → moment u p = moment u q)
    (R : Word k → ℝ) (hR : low (e+1) R) :
    (∑ t, R t • p t) = ∑ t, R t • q t := by
  obtain ⟨d,hd,hR⟩ := hR
  simp only [hR,pair_moment]
  apply sum_congr rfl
  intro u _
  by_cases hu : u.card ≤ e
  · rw [h u (le_min hu (by simpa using card_le_univ u))]
  · rw [hd _ (by omega),zero_smul,zero_smul]

def Matches (e : ℕ) (w : Word k → J → ℤ) (f : H → J → ℝ) (c : Params k H) :=
  ∀ R : Word k → ℝ, low (e+1) R →
    (∑ t, R t • castRow (w t)) = ∑ t, R t • sign t • f (slot t c)

lemma good_matches {a : Word k → Params k H → J → ℤ} {f : H → J → ℝ}
    {c : Params k H} (h : Good a (min e k) f c) :
    Matches e (weights (fun u => a u c)) f c := by
  apply pair_low
  intro u hu
  rw [moment_cast,moment_weights,moment_face,h u hu]

theorem boolean_recovery [Fintype H] {a : Word k → Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Laws a (min e k) η) (hb : 0 ≤ B)
    (hm : ∀ u c j, |(a u c j : ℝ)| ≤ B) (hs : Small k η) :
    ∃ (w : Params k H → Word k → J → ℤ) (f : H → J → ℝ),
      (∀ c u, moment u (w c) = a u c) ∧ (∀ c t j, |(w c t j : ℝ)| ≤ volume k * B) ∧
      Primitive k (min e k) B f ∧
      pr (fun c => ¬Matches e (w c) f c) ≤ volume k * commonCost k * η := by
  obtain ⟨f,hf,hg⟩ := recover hη ha hb (fun u _ => hm u) hs (min_le_right _ _)
  refine ⟨fun c => weights (fun u => a u c),f,fun _ _ => moment_weights _ _,
    fun c => weights_bound (fun u j => hm u c j),hf,?_⟩
  exact (pr_mono fun _ hc hu => hc (good_matches hu)).trans hg

#print axioms boolean_recovery
end Cyclic.Orders.Moments
end
