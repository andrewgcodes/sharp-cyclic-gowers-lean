import OrdersMomentsPrimitive

/-! Correction of an almost polynomial map, then rigidity over the reals. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A J : Type} [AddCommGroup H] [AddCommGroup A]

lemma diff_sub (s : Word k) (f g : H → A) (c : Params k H) :
    diff s (f-g) c = diff s f c - diff s g c := by
  simp only [diff,Pi.sub_apply,signed_sub]

lemma diff_const (s : Word k) (hs : s.Nonempty) (a : A) (c : Params k H) :
    diff s (fun _ => a) c = 0 := by
  obtain ⟨i,hi⟩ := hs
  rw [diff,← insert_erase hi,signed_insert (notMem_erase _ _),sub_self]

variable [Fintype H]

lemma pr_anchored_tail (i : Fin k) (x : H) (P : Params k H → Prop) :
    pr (fun z : Steps k H × H => P (tail i (z.1,x) z.2)) = pr P := by
  let f := fun z : Steps k H × H => (Function.update z.1 i z.2,z.1 i)
  have hf (a b) : f (a+b) = f a + f b := Prod.ext (update_add _ _ _ _ _) rfl
  have hs : Function.Surjective f := by
    rintro ⟨h,y⟩
    exact ⟨(Function.update h i y,h i),by simp [f]⟩
  simpa only [Prod.mk_add_mk,zero_add,f,tail] using pr_affine f hf hs P (0,x)

lemma diff_mode {s : Word k} {f : H → A} {η : ℝ}
    (h : pr (fun c => diff s f c ≠ 0) ≤ η) (x : H) :
    ∃ a, pr (fun t => diff s f (t,x) ≠ a) ≤ k * η := by
  suffices ∀ i, pr (fun z : Steps k H × H =>
      diff s f (z.1 + pin i z.2,x) ≠ diff s f (z.1,x)) ≤ η by
    obtain ⟨t,ht⟩ := mode (f := fun t => diff s f (t,x)) this
    exact ⟨_,ht⟩
  intro i
  refine (pr_mono ?_).trans ((pr_anchored_tail i x _).le.trans h)
  intro z hz he
  apply hz
  change diff s f (grow i (z.1,x) z.2) = _
  rw [diff_split s f i (z.1,x) z.2,he,ite_self,add_zero]

theorem correct {s : Word k} {f : H → A} {η : ℝ}
    (h : pr (fun c => diff s f c ≠ 0) ≤ η)
    (hsmall : k * η ≤ 1/4) (hun : volume k * (k*η) < 1) :
    ∃ g, (∀ c, diff s g c = 0) ∧ pr (fun x => f x ≠ g x) ≤ 2*η := by
  choose D hd using diff_mode h
  refine ⟨f-D,?_,?_⟩
  · intro c
    have hv (u : Word k) := (pr_shift_sub (fun t => diff s f (t,slot u c) ≠ D (slot u c))
      (mask u c.1)).le.trans (hd (slot u c))
    have hu := pr_union_bound hv
    rw [size_word] at hu
    obtain ⟨t,ht⟩ := exists_not (hu.trans_lt hun)
    push Not at ht
    rw [diff_sub,sub_eq_zero,← predict_exact (diff_split s f) c t]
    exact signed_congr fun u _ => ht u
  · have hf : pr (fun z : H × Steps k H => diff s f (z.2,z.1) ≠ 0) ≤ η :=
      (pr_iso (Equiv.prodComm _ _) (fun c => diff s f c ≠ 0)).le.trans h
    have hl := mode_loss (Q := fun x t => diff s f (t,x)) (f := D) (g := fun _ => 0)
      (fun x => (hd x).trans hsmall) hf
    exact (pr_mono fun x hx e => hx (by simp [e])).trans hl

lemma rigid {s : Word k} {f : H → J → ℝ} (hf : ∀ c, diff s f c = 0) (x y : H) :
    f x = f y := by
  ext j
  let a := fun z : H => fun u : Word k => 𝔼 t : Steps k H, f (slot u (t,z)) j
  have ha (z : H) : signed s (a z) = 0 := by
    have hz (t : Steps k H) : signed s (fun u => f (slot u (t,z)) j) = 0 := by
      rw [← signed_apply s (fun u => f (slot u (t,z))) j]
      exact congrFun (hf (t,z)) j
    unfold a
    rw [← signed_expect s (fun t u => f (slot u (t,z)) j)]
    simp only [hz,Fintype.expect_const]
  have he {u : Word k} (hu : u ≠ ∅) : a x u = a y u := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hu
    apply Fintype.expect_equiv (Equiv.addRight (pin i (x-y)))
    intro t
    have hs : ∑ l ∈ u, pin i (x-y) l = x-y := by simp [pin,hi]
    have hv : slot u (t,x) = slot u (t + pin i (x-y),y) := by
      simp only [slot_eq,Pi.add_apply,sum_add_distrib,hs]
      abel
    rw [hv]
    rfl
  have hxy := (ha x).trans (ha y).symm
  rw [← sub_eq_zero,← signed_sub,signed,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at hxy
  · simpa [a,slot_eq,sub_eq_zero] using hxy
  · intro u _ hu
    rw [he hu,sub_self,smul_zero]

theorem real_constant {s : Word k} {f : H → J → ℝ} {η : ℝ}
    (h : pr (fun c => diff s f c ≠ 0) ≤ η)
    (hsmall : k * η ≤ 1/4) (hun : volume k * (k*η) < 1) :
    ∃ a, pr (fun x => f x ≠ a) ≤ 2*η := by
  obtain ⟨g,hg,he⟩ := correct h hsmall hun
  exact ⟨g 0,(pr_mono (fun x hx e => hx (e.trans (rigid hg x 0)))).trans he⟩

#print axioms correct
#print axioms real_constant
end Cyclic.Orders.Moments
end
