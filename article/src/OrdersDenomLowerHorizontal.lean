import OrdersDenomLowerVertical

/-! Surjectivity on the first filtration layer implies surjectivity on
the entire shift model. First produce monomials modulo lower degree by
successive differences, then remove the lower terms in reverse order. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

namespace Rigidity

lemma update_eq {α β : Label m r} {i : Fin m} (ha : α i = none) (hb : β i = none)
    (j : Fin r) : Function.update α i (some j) = Function.update β i (some j) ↔ α = β := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  funext k
  by_cases hk : k = i
  · rw [hk,ha,hb]
  simpa only [Function.update_of_ne hk] using congrFun h k

lemma coeff_sum (P : Coeff m r) :
    ∑ β, Pi.single β (P β) = P := by
  funext γ
  simp [Finset.sum_apply,Pi.single_apply]

variable (H : Subgroup (model m r).Point)

def Full : Prop := ∀ x : Vec (dim m r), ∃ y, (model m r).ofVec y ∈ H ∧ (model m r).Agree 2 y x

namespace Full
variable {H} (h : Full H)
include h

lemma match_top (a : Vec (m*r)) (P : Coeff m r) :
    ∃ Q : Coeff m r, point a Q ∈ H ∧ ∀ β, m ≤ (support β).card → Q β = P β := by
  obtain ⟨y,hy,he⟩ := h (pack (⟨a,P⟩ : Elt m r))
  have ha : (read m r y).a = a := by
    funext j
    have ht := he (key (.time j : Slot m r)) (by rw [model_weight]; exact Nat.lt_succ_self 1)
    rw [pack_key] at ht
    exact ht
  refine ⟨(read m r y).c,?_,?_⟩
  · rw [← ha]
    change (model m r).ofVec (pack (read m r y)) ∈ H
    rwa [pack_read]
  intro β hβ
  have ht := he (key (.coeff β)) (by rw [model_weight,wt]; omega)
  rw [pack_key] at ht
  exact ht

lemma diff {P : Coeff m r} (hp : P ∈ polynomials H) (a : Vec (m*r)) :
    shift P a - P ∈ polynomials H := by
  obtain ⟨Q,hQ,_⟩ := h.match_top a 0
  exact (polynomials H).sub_mem (stable H hQ hp) hp

theorem leading (hr : 1 ≤ r) (β : Label m r) (t : ℝ) :
    ∃ P ∈ polynomials H, ∀ γ, (support β).card ≤ (support γ).card →
      P γ = if γ = β then t else 0 := by
  suffices ∀ n : ℕ, ∀ α : Label m r, m ≤ (support α).card + n →
      ∃ P ∈ polynomials H, ∀ γ, (support α).card ≤ (support γ).card →
        P γ = if γ = α then t else 0 from this m β (by omega)
  intro n
  induction n with
  | zero =>
    intro α hα
    obtain ⟨P,hp,he⟩ := h.match_top 0 (Pi.single α t)
    exact ⟨P,hp,fun γ hγ => (he γ (by omega)).trans (Pi.single_apply _ _ _)⟩
  | succ n ih =>
    intro α hα
    by_cases htop : m ≤ (support α).card
    · exact ih α (by omega)
    obtain ⟨i,hi⟩ : ∃ i, α i = none := by
      by_contra! hh
      have he : support α = univ := eq_univ_of_forall (fun i => mem_support.mpr (hh i))
      rw [he,card_univ,Fintype.card_fin] at htop
      exact htop le_rfl
    let j : Fin r := ⟨0,hr⟩
    obtain ⟨P,hp,he⟩ := ih (Function.update α i (some j))
      (by rw [support_update_card i j hi]; omega)
    refine ⟨_,h.diff hp (axis (idx i j) 1),fun γ hγ => ?_⟩
    rw [shift_axis_coeff]
    by_cases hg : γ i = none
    · rw [if_pos hg,mul_one,he _ (by
          rw [support_update_card i j hg,support_update_card i j hi]
          omega)]
      simp only [update_eq hg hi]
    rw [if_neg hg,if_neg (show γ ≠ α from fun e => hg (e ▸ hi))]

theorem singleton (hr : 1 ≤ r) (β : Label m r) (t : ℝ) :
    Pi.single β t ∈ polynomials H := by
  suffices ∀ n : ℕ, ∀ α : Label m r, (support α).card < n → ∀ c : ℝ,
      Pi.single α c ∈ polynomials H from this _ β (Nat.lt_succ_self _) t
  intro n
  induction n with
  | zero => intro α hα; omega
  | succ n ih =>
    intro α hα c
    obtain ⟨P,hp,he⟩ := h.leading hr α c
    let Q : Coeff m r := P - Pi.single α c
    have hq : Q ∈ polynomials H := by
      rw [← coeff_sum Q]
      apply AddSubgroup.sum_mem
      intro γ _
      rcases lt_or_ge (support γ).card (support α).card with hlt|hle
      · exact ih γ (by omega) _
      have hz : Q γ = 0 := by
        unfold Q
        rw [Pi.sub_apply,he γ hle,Pi.single_apply,sub_self]
      rw [hz,Pi.single_zero]
      exact (polynomials H).zero_mem
    have hs := (polynomials H).sub_mem hp hq
    unfold Q at hs
    rwa [sub_sub_cancel] at hs

theorem all_polynomials (hr : 1 ≤ r) (P : Coeff m r) : poly P ∈ H := by
  change P ∈ polynomials H
  rw [← coeff_sum P]
  exact AddSubgroup.sum_mem _ fun β _ => h.singleton hr β _

theorem top (hr : 1 ≤ r) : H = ⊤ := by
  apply H.eq_top_iff'.mpr
  intro g
  obtain ⟨a,P,rfl⟩ := point_surjective g
  obtain ⟨Q,hq,_⟩ := h.match_top a 0
  have hh := H.mul_mem hq (h.all_polynomials hr (P-Q))
  rwa [point_poly,add_sub_cancel] at hh

end Full
end Rigidity

theorem horizontal_top (_hm : 1 ≤ m) (hr : 1 ≤ r) (H : Subgroup (model m r).Point)
    (h : ∀ x : Vec (dim m r), ∃ y, (model m r).ofVec y ∈ H ∧ (model m r).Agree 2 y x) :
    H = ⊤ := Rigidity.Full.top h hr

#print axioms Rigidity.Full.leading
#print axioms horizontal_top
end Cyclic.Orders.Nil.Lower
end
