import OrdersPromoteUpperDefs

/-! Freeze one collection of dummy coordinates after resampling.
The value chosen on each projected cube is actually attained. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Upper
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η : ℝ} {B : Balls V} {a : Word k → Params k H → V}

def refresh (s : Word k) (c : Params k H) (t : Steps k H) : Params k H :=
  (fun i => if i ∈ s then t i else c.1 i,c.2)

lemma refresh_insert {s : Word k} {i : Fin k} (hi : i ∉ s) (c : Params k H) (t : Steps k H) :
    refresh (insert i s) c t = grow i (refresh s c t) (t i - c.1 i) := by
  refine Prod.ext ?_ rfl
  ext u
  by_cases h : u = i
  · subst u; simp [refresh,grow,hi,pin_self]
  simp [refresh,grow,h,pin_ne h]

omit [AddCommGroup H] in
lemma refresh_fixed (u : Word k) (hu : u.card = j) (c d : Params k H) (t : Steps k H)
    (h : baseProj u hu c = baseProj u hu d) : refresh u c t = refresh u d t := by
  refine Prod.ext ?_ (congrArg (fun p : Params (k-j) H => p.2) h)
  funext i
  by_cases hi : i ∈ u
  · simp [refresh,hi]
  have hm : i ∈ univ.map (free u hu) := by rw [free_map]; exact mem_compl.mpr hi
  obtain ⟨l,_,rfl⟩ := mem_map.mp hm
  simp only [refresh,if_neg hi]
  exact congrFun (congrArg (fun p : Params (k-j) H => p.1) h) l

variable [Fintype H]

lemma pr_refresh {s : Word k} {i : Fin k} (hi : i ∉ s) (P : Params k H × H → Prop) :
    pr (fun z : Params k H × Steps k H =>
      P (refresh s z.1 z.2,z.2 i - z.1.1 i)) = pr P := by
  let p := fun z : Params k H × Steps k H => (refresh s z.1 z.2,z.2 i - z.1.1 i)
  apply pr_hom p
  · intro x y
    apply Prod.ext
    · refine Prod.ext ?_ rfl
      ext l
      by_cases h : l ∈ s <;> simp [p,refresh,h]
    simp only [p,Prod.fst_add,Prod.snd_add,Pi.add_apply]; abel
  rintro ⟨c,b⟩
  refine ⟨(c,c.1 + pin i b),?_⟩
  apply Prod.ext
  · refine Prod.ext ?_ rfl
    funext l
    by_cases hl : l ∈ s
    · have hn : l ≠ i := fun e => hi (e ▸ hl)
      simp [p,refresh,hl,pin_ne hn]
    simp [p,refresh,hl]
  simp [p,pin_self]

lemma dummy (ha : MetricLaws B D a j η) (u : Word k) (hu : u.card = j)
    (i : Fin k) (hi : i ∈ u) :
    pr (fun z : Params k H × H => ¬B.near D
      (a u (lower u (grow i z.1 z.2)) - a u (lower u z.1))) ≤ η := by
  let e := ((translateEquiv u (H := H)).prodCongr (Equiv.refl H)).trans (swapTest i)
  let P := fun z : Params k H × H => ¬∀ v, v.card ≤ j → TestEq B D a i z.1 z.2 v
  refine (pr_mono ?_).trans ((pr_iso e P).le.trans (ha.split i))
  rintro ⟨c,b⟩ hn he
  apply hn
  have hv := he u hu.le
  change TestEq B D a i (swapTest i (lower u c,b)).1 (swapTest i (lower u c,b)).2 u at hv
  rw [TestEq,if_pos hi,swapTest_grow,swapTest_tail] at hv
  rw [lower_grow,if_pos hi]
  exact hv.1

lemma refresh_bound {f : Params k H → V} (s : Word k)
    (h : ∀ i ∈ s, pr (fun z : Params k H × H =>
      ¬B.near D (f (grow i z.1 z.2) - f z.1)) ≤ η) :
    pr (fun z : Params k H × Steps k H =>
      ¬B.near (s.card*D) (f (refresh s z.1 z.2) - f z.1)) ≤ s.card*η := by
  induction s using Finset.induction_on with
  | empty =>
    have he (c : Params k H) (t) : refresh ∅ c t = c := by simp [refresh]
    simp [Gowers.pr_expect,he,B.zero]
  | @insert i s hi ih =>
    have h₁ := ih (fun l hl => h l (mem_insert_of_mem hl))
    have h₂ := (pr_refresh hi (fun z : Params k H × H =>
      ¬B.near D (f (grow i z.1 z.2) - f z.1))).le.trans (h i (mem_insert_self _ _))
    rw [card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul,Nat.add_comm _ D,
      Nat.cast_succ,add_mul,one_mul]
    refine combine h₁ h₂ ?_
    intro z hx hy
    rw [not_not,refresh_insert hi]
    exact B.join (not_not.mp hy) (not_not.mp hx)

theorem representative (ha : MetricLaws B D a j η) (u : Word k) (hu : u.card = j) :
    ∃ R : Params (k-j) H → V, (∀ y, ∃ c, R y = a u c) ∧
      pr (fun c => ¬B.near (j*D) (a u c - R (upperProj u hu c))) ≤ j*η := by
  let f := fun c => a u (lower u c)
  have h := refresh_bound (f := f) u (dummy ha u hu)
  rw [hu] at h
  obtain ⟨t,ht⟩ := choose_slice' (fun c t => ¬B.near (j*D) (f (refresh u c t) - f c))
  let v := Function.surjInv (baseProj_surj (H := H) u hu)
  let R := fun y => f (refresh u (v y) t)
  refine ⟨R,fun y => ⟨_,rfl⟩,?_⟩
  refine (pr_mono ?_).trans ((pr_iso (translateEquiv u).symm
    (fun c => ¬B.near (j*D) (f (refresh u c t) - f c))).le.trans (ht.trans h))
  intro c hn he
  change B.near _ (f (refresh u (upper u c) t) - f (upper u c)) at he
  have heq : R (upperProj u hu c) = f (refresh u (upper u c) t) :=
    congrArg f (refresh_fixed u hu _ _ _ (Function.surjInv_eq (baseProj_surj u hu) _))
  apply hn
  rw [heq]
  simpa only [f,lower_upper] using B.symm he

#print axioms representative
end Cyclic.Orders.Agreement.Upper
end
