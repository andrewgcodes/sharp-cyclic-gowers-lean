import OrdersMomentsExpand

/-! At any base x, even a completely exceptional one, use a random predictor
with a single parameter v for the whole row. Its change along an active axis
is itself a predictor at a *uniform* cube, by formal cancellation. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

def rowTest (s : Word k) (r : Params k H → A) (x : H) (w : Steps k H → A)
    (i : Fin k) (h : Steps k H) (b : H) : Prop :=
  w (h + pin i b) = w h + if i ∈ s then r (tail i (h,x) b) else 0

def fail (s : Word k) (r : Params k H → A) (x : H) (w : Steps k H → A)
    (z : Steps k H × H) : Prop :=
  ∃ i, ¬rowTest s r x w i z.1 z.2

variable [Fintype H]

lemma pr_random_tail (i : Fin k) (x : H) (P : Params k H × Steps k H → Prop) :
    pr (fun z : Steps k H × Steps k H × H =>
      P (tail i (z.2.1,x) z.2.2,z.1 - pin i (z.2.1 i))) = pr P := by
  let f := fun z : Steps k H × Steps k H × H =>
    ((Function.update z.2.1 i z.2.2,z.2.1 i),z.1 - pin i (z.2.1 i))
  have hf (a b) : f (a+b) = f a + f b := by
    refine Prod.ext (Prod.ext (update_add _ _ _ _ _) rfl) ?_
    simp only [f,Prod.fst_add,Prod.snd_add,Pi.add_apply,pin_add]
    abel
  have hs : Function.Surjective f := by
    rintro ⟨⟨h,y⟩,t⟩
    exact ⟨(t + pin i y,Function.update h i y,h i),by simp [f]⟩
  simpa only [Prod.mk_add_mk,zero_add,f,tail] using pr_affine f hf hs P ((0,x),0)

lemma size_index (k : ℕ) : Counting.size (Fin k) = k := by simp [Counting.size]

lemma good_row {s : Word k} {r : Params k H → A} {η : ℝ} (hη : 0 ≤ η)
    (hr : Approx s r η) (x : H) :
    ∃ v : Steps k H,
      pr (fail s r x (fun h => predict s r (h,x) v)) ≤ k * (volume k * η) := by
  obtain ⟨v,hv⟩ := choose_slice (fun v => fail s r x (fun h => predict s r (h,x) v))
  refine ⟨v,hv.trans ?_⟩
  rw [← size_index k]
  let P := fun z : Params k H × Steps k H => predict s r z.1 z.2 ≠ r z.1
  refine pr_union_bound (P := fun i (z : Steps k H × Steps k H × H) =>
    ¬rowTest s r x (fun h => predict s r (h,x) z.1) i z.2.1 z.2.2) ?_
  intro i
  refine (pr_mono ?_).trans ((pr_random_tail i x P).le.trans (predict_bound hη hr))
  rintro ⟨v,h,b⟩ hbad heq
  apply hbad
  change predict s r (grow i (h,x) b) v = _
  rw [predict_grow]
  rw [heq]

lemma fail_mean {s : Word k} {r : Params k H → A} {η : ℝ} (hr : Approx s r η) :
    pr (fun z : H × Steps k H × H => fail s r z.1 (fun h => r (h,z.1)) z.2) ≤ k * η := by
  let e : (H × Steps k H × H) ≃ (Params k H × H) :=
    ⟨fun z => ((z.2.1,z.1),z.2.2),fun z => (z.1.2,z.1.1,z.2),fun _ => rfl,fun _ => rfl⟩
  rw [← size_index k]
  refine pr_union_bound (P := fun i z => ¬Split s r i (e z).1 (e z).2) ?_
  intro i
  exact (pr_iso e (fun z => ¬Split s r i z.1 z.2)).le.trans (hr i)

structure Anchored (s : Word k) (r W : Params k H → A) (δ : ℝ) : Prop where
  test (x : H) : pr (fail s r x (fun h => W (h,x))) ≤ δ
  form (x : H) : (∀ h, W (h,x) = r (h,x)) ∨
    ∃ v, ∀ h, W (h,x) = predict s r (h,x) v

lemma anchor {s : Word k} {r : Params k H → A} {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hr : Approx s r η) (hsmall : k * (volume k * η) ≤ δ) :
    ∃ W, Anchored s r W δ ∧ pr (fun c => W c ≠ r c) ≤ k * η / δ := by
  let test := fun x => fail s r x (fun h => r (h,x))
  let bad := fun x => δ < pr (test x)
  have hb : pr bad ≤ k * η / δ := by
    rw [le_div_iff₀ hδ]
    exact (pr_partial bad test (fun _ h => le_of_lt h)).trans (fail_mean hr)
  choose v hv using good_row hη hr
  let W := fun c : Params k H => if bad c.2 then predict s r c (v c.2) else r c
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro x
    by_cases e : bad x
    · simpa only [W,if_pos e] using (hv x).trans hsmall
    · simpa only [W,if_neg e] using (le_of_not_gt e : pr (test x) ≤ δ)
  · intro x
    by_cases e : bad x
    · exact .inr ⟨v x,fun h => if_pos e⟩
    · exact .inl fun h => if_neg e
  · refine (pr_mono ?_).trans ((pr_second bad (Steps k H)).le.trans hb)
    exact fun _ he => by_contra fun e => he (if_neg e)

#print axioms anchor
end Cyclic.Orders.Moments
end
