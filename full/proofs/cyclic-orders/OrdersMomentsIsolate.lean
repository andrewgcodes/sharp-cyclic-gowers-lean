import OrdersMomentsLocal
import OrdersMomentsCorrection

/-! Isolating one coefficient from an identity modulo finite lower lists.
The lower dictionary and its coefficient bound may be chosen locally at h.
A single arbitrary fixed tag cancels in every positive order. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e n : ℕ} {H A I D : Type} [AddCommGroup H] [AddCommGroup A]

def box [Fintype I] (g : I → A) : Budget A where
  holds n a := ∃ w : I → ℤ, (∀ i, (w i).natAbs ≤ n) ∧ a = ∑ i, w i • g i
  zero := ⟨0,by simp,by simp⟩
  mono := fun h ⟨w,hw,he⟩ => ⟨w,fun i => (hw i).trans h,he⟩
  neg := by
    rintro _ _ ⟨w,hw,rfl⟩
    exact ⟨-w,fun i => by simpa using hw i,by simp [sum_neg_distrib]⟩
  add := by
    rintro _ _ _ _ ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨w+v,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hw i) (hv i)),?_⟩
    simp only [Pi.add_apply,add_smul,sum_add_distrib]

variable [Fintype I] [Fintype D]

lemma expanded_test (a : D → Fin e → I) (ha : Function.Injective (fun z => multiplicity (a z)))
    (B : D → (Fin e → H) → A) (hz : ∀ z, vanishes (B z)) (hs : ∀ z, symm (B z))
    (z : D) (h : Fin e → H) :
    signed univ (fun t => ∑ j, ∑ r, B j (term (a z) (a j) h r t)) =
      (∏ i, (multiplicity (a z) i).factorial) • (((-1:ℤ)^e) • B z h) := by
  have he (j : D) :
      signed univ (fun t => ∑ r, B j (term (a z) (a j) h r t)) =
      ∑ r : Fin e → Fin e, if Function.Bijective r ∧ ∀ i, a z (r i) = a j i
        then ((-1:ℤ)^e) • B j h else 0 := by
    rw [signed_sum _ (fun t r => B j (term (a z) (a j) h r t))]
    exact sum_congr rfl fun r _ => term_sum_raw (B j) (hs j) (hz j) _ _ _ _
  rw [signed_sum _ (fun t j => ∑ r, B j (term (a z) (a j) h r t)),
    sum_eq_single_of_mem z (mem_univ z)]
  · rw [he,← sum_filter,sum_const,matching_count]
  · intro j _ hj
    rw [he]
    apply sum_eq_zero
    exact fun _ _ => if_neg (fun h₁ => hj (ha (matching_necessary h₁.1 h₁.2)))

def extractCost (e d n : ℕ) := 2^e * (n + d * expansionCost e)

lemma Budget.unsign (Q : Budget A) {a : A} {b : ℕ}
    (h : Q.holds n (((-1:ℤ)^b) • a)) : Q.holds n a := by
  have hg := Q.sign h b
  rw [smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul] at hg
  exact hg

theorem isolate (Q : Budget A) (he : 0 < e)
    (a : D → Fin e → I) (ha : Function.Injective (fun z => multiplicity (a z)))
    (B : D → (Fin e → H) → A) (hz : ∀ z, vanishes (B z)) (hs : ∀ z, symm (B z))
    (z : D) (h : Fin e → H) (hb : ∀ j, localDefects Q h (B j)) (tag : A)
    (hp : ∀ t, Q.holds n ((∑ j, B j (inputs (a z) h t ∘ a j)) - tag)) :
    Q.holds (extractCost e (Fintype.card D) n)
      ((∏ i, (multiplicity (a z) i).factorial) • B z h) := by
  let F := fun t => ∑ j, ∑ r, B j (term (a z) (a j) h r t)
  have hu (t : Word e) : Q.holds (n + Fintype.card D * expansionCost e) (F t - tag) := by
    have hd := Q.sum univ _ (fun j _ => Q.expand (hz j) (hb j) (a z) (a j) t)
    rw [card_univ,sum_sub_distrib] at hd
    have hw := Q.add (hp t) (Q.neg hd)
    dsimp only [F]
    convert hw using 1
    abel
  have hv := Q.alt (fun t => F t - tag) hu
  have ht : signed (univ : Word e) (fun _ => tag) = 0 :=
    signed_unused ⟨0,he⟩ fun _ => rfl
  rw [signed_sub,ht,sub_zero] at hv
  unfold F at hv
  rw [expanded_test a ha B hz hs z h,smul_comm] at hv
  exact Q.unsign hv

#print axioms isolate
end Cyclic.Orders.Moments
end
