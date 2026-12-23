import OrdersMomentsHomogeneous

/-! Extending a relation from basis letters to bounded signed forms.
Work one slot at a time. No bound depends on the size of the source
group or on real readout coefficients. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
variable {e n b : ℕ} {V A : Type} [AddCommGroup V] [AddCommGroup A]

lemma word_estimate (Q : Moments.Budget A) (f : V → A) (U : Finset V)
    (hz : f 0 = 0) (ha : ∀ a ∈ U, Q.holds b (f a))
    (hadd : ∀ x y, Span U n x → Span U n y → Q.holds 1 (f (x+y) - (f x + f y)))
    {x : V} (hx : Span U n x) : Q.holds (n*(b+2)) (f x) := by
  induction n generalizing x with
  | zero =>
    have he := mem_forms.mpr hx
    simp [forms] at he
    rw [he,hz,zero_mul]
    exact Q.zero
  | succ n ih =>
    obtain ⟨⟨a,x⟩,hc,rfl⟩ := mem_image.mp (mem_forms.mpr hx)
    obtain ⟨h₁,h₂⟩ := mem_product.mp hc
    dsimp only at h₁ h₂
    have hh := mem_forms.mp h₂
    have hm : Span U (n+1) a ∧ Q.holds (b+1) (f a) := by
      rcases mem_letters.mp h₁ with h|h|h
      · subst a
        exact ⟨Span.nil,by rw [hz]; exact Q.mono (Nat.zero_le _) Q.zero⟩
      · exact ⟨(Span.atom h).mono (by omega),Q.mono (by omega) (ha _ h)⟩
      · have hn := (Span.atom h).mono (by omega : 1 ≤ n+1)
        have hp : Span U (n+1) a := by simpa using hn.neg
        have hr := hadd a (-a) hp hn
        rw [add_neg_cancel,hz,zero_sub] at hr
        have hh' := Q.add (Q.neg (ha _ h)) (Q.neg hr)
        exact ⟨hp,by simpa using hh'⟩
    have hv := ih (fun u v hu hv => hadd u v (hu.mono (by omega)) (hv.mono (by omega))) hh
    have hs := Q.add (hadd a x hm.1 (hh.mono (by omega))) (Q.add hm.2 hv)
    rw [sub_add_cancel] at hs
    exact Q.mono (by rw [Nat.succ_mul];omega) hs

def extensionSize (n e : ℕ) := (3*n+1)^e

lemma extend_agreement (Q : Moments.Budget A) (f : (Fin e → V) → A) (U : Finset V)
    (hn : 1 ≤ n) (hz : Moments.vanishes f)
    (ha : ∀ m : Fin e → V, (∀ i, m i ∈ U) → f m = 0)
    (hadd : ∀ m : Fin e → V, (∀ j, Span U n (m j)) → ∀ i x y, Span U n x → Span U n y →
      Q.holds 1 (f (Function.update m i (x+y)) -
        (f (Function.update m i x) + f (Function.update m i y))))
    (m : Fin e → V) (hm : ∀ j, Span U n (m j)) : Q.holds (extensionSize n e) (f m) := by
  suffices ∀ s : Word e, ∀ g : Fin e → V, (∀ j, Span U n (g j)) → (∀ j ∉ s, g j ∈ U) →
      Q.holds (extensionSize n s.card) (f g) by
    simpa using this univ m hm (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hg
    rw [ha g (by simpa using hg)]
    exact Q.mono (Nat.zero_le _) Q.zero
  | @insert i s hi ih =>
    intro g hg hfix
    let F := fun a => f (Function.update g i a)
    have hb (a) (ha : a ∈ U) : Q.holds (extensionSize n s.card) (F a) := by
      apply ih
      · intro j
        by_cases he : j = i
        · subst j; rw [Function.update_self]; exact (Span.atom ha).mono hn
        rw [Function.update_of_ne he]
        exact hg j
      · intro j hj
        by_cases he : j = i
        · subst j; simpa using ha
        rw [Function.update_of_ne he]
        exact hfix j (by simp [he,hj])
    have he := word_estimate Q F U (hz _ i (Function.update_self _ _ _)) hb
      (hadd g hg i) (hg i)
    change Q.holds _ (f (Function.update g i (g i))) at he
    rw [Function.update_eq_self] at he
    apply Q.mono _ he
    unfold extensionSize
    rw [card_insert_of_notMem hi,pow_succ]
    have hpos : 0 < (3*n+1)^s.card := by positivity
    nlinarith

end Reduce
#print axioms Reduce.extend_agreement
end Cyclic.Orders.Agreement
end
