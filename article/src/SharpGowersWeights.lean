import SharpGowersDefs
import SharpNetworkDefs
import GowersOrthogonality

/-! The four slots of a parallelogram have independent triples, including
when some of the resulting labels agree. -/
noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open scoped Classical
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]

variable {ι : Type} [Fintype ι]

def sqGood (A : H → Prop) (q : H → Z d) (v : H × H × H) :=
  ((A v.1 ∧ A (v.1+v.2.1)) ∧ (A v.2.2 ∧ A (v.2.2+v.2.1))) ∧
    q v.1 - q (v.1+v.2.1) - (q v.2.2 - q (v.2.2+v.2.1)) = 0

def event (A : H → Prop) (q : H → ι) (i : ι) (x : H) := A x ∧ q x = i

def jointEvent (A : H → Prop) (q : H → ι) (lab : ι → Z d)
    (i j k l : ι) (v : H × H × H) : Prop :=
  event A q i v.1 ∧ event A q j (v.1+v.2.1) ∧ event A q k v.2.2 ∧
    event A q l (v.2.2+v.2.1) ∧ lab i - lab j - lab k + lab l = 0

theorem triple_bound (E : H × H × H → Prop) (f : H × H × H → H × H × H)
    (P Q R : H → Prop) (hi : Function.Injective f)
    (h : ∀ u, E u → P (f u).1 ∧ Q (f u).2.1 ∧ R (f u).2.2) :
    Cube.pr E ≤ Cube.pr P * Cube.pr Q * Cube.pr R := by
  rw [Cube.pr_num, Cube.pr_num, Cube.pr_num, Cube.pr_num]
  have hn := num_inj (P := E) (Q := fun u : H × H × H => P u.1 ∧ Q u.2.1 ∧ R u.2.2)
    f h (fun _ _ _ _ hh => hi hh)
  rw [num_prod P (fun u : H × H => Q u.1 ∧ R u.2), num_prod] at hn
  apply le_trans (div_le_div_of_nonneg_right hn (size_nonneg _))
  simp only [size_prod,div_mul_div_comm,mul_assoc,le_refl]

omit [Fintype H] [AddCommGroup H] in
theorem event_sum (A : H → Prop) (q : H → ι) (P : ι → Prop) (x : H) :
    (∑ i, if event A q i x ∧ P i then (1:ℝ) else 0) =
      if A x ∧ P (q x) then 1 else 0 := by
  rw [sum_eq_single_of_mem (q x) (mem_univ _)]
  · simp [event]
  · intro i _ hi
    exact if_neg (fun h => hi h.1.2.symm)

omit [AddCommGroup H] in
theorem event_prob [Nonempty H] (A : H → Prop) (q : H → ι) (P : ι → Prop) :
    (∑ i, if P i then Cube.pr (event A q i) else 0) =
      Cube.pr (fun x => A x ∧ P (q x)) := by
  have he (i : ι) : (if P i then Cube.pr (event A q i) else 0) =
      𝔼 x, if event A q i x ∧ P i then (1:ℝ) else 0 := by
    by_cases h : P i <;> simp [h, Gowers.pr_expect]
  simp only [he, ← expect_sum_comm, event_sum]
  rw [Gowers.pr_expect]
  exact expect_congr rfl fun x _ => by by_cases h : A x ∧ P (q x) <;> simp [h]

theorem weighted_graph (hw : Weighted) :
    ∃ C : ℕ, ∀ {H : Type} [AddCommGroup H] [Fintype H] {d n : ℕ}, 2 ≤ n →
      ∀ (S : Finset (Z d)) (A : H → Prop) (q : H → S),
      eps n ≤ Cube.pr (sqGood A (fun x => (q x).val)) →
      ∃ W ⊆ S, rank W ≤ C*n ∧ eps (C*n) ≤ Cube.pr (fun x => A x ∧ (q x).val ∈ W) := by
  obtain ⟨C,hC⟩ := hw
  refine ⟨C,?_⟩
  intro H _ _ d n hn S A q he
  let lab := fun i : S => i.val
  let F := event A q
  let w := fun i => Cube.pr (F i)
  let E := jointEvent A q lab
  let ν := fun i j k l => Cube.pr (E i j k l)
  have h1 : (∑ i, w i) ≤ 1 := by
    have ht := event_prob A q (fun _ => True)
    simp only [if_true, and_true] at ht
    exact ht.le.trans (Cube.pr_range _).2
  have hzero (i j k l) (h : 0 < ν i j k l) : lab i - lab j - lab k + lab l = 0 := by
    obtain ⟨_,ht⟩ := Cube.pr_exists h
    exact ht.2.2.2.2
  have h2 : eps n ≤ ∑ i, ∑ j, ∑ k, ∑ l, ν i j k l := by
    have hq : Cube.pr (sqGood A (fun x => (q x).val)) ≤
        Cube.pr (fun v => ∃ t : S × S × S × S, E t.1 t.2.1 t.2.2.1 t.2.2.2 v) := by
      refine Cube.pr_mono fun ⟨x,h,z⟩ hv => ?_
      obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,hz⟩ := hv
      refine ⟨(q x,q (x+h),q z,q (z+h)),⟨h₁,rfl⟩,⟨h₂,rfl⟩,⟨h₃,rfl⟩,⟨h₄,rfl⟩,?_⟩
      change (q x).val - (q (x+h)).val - (q z).val + (q (z+h)).val = 0
      rw [sub_sub_eq_add_sub] at hz
      convert hz using 1
      abel
    apply he.trans
    apply hq.trans
    have h := Cube.pr_union (fun t : S × S × S × S => E t.1 t.2.1 t.2.2.1 t.2.2.2)
    simp only [Fintype.sum_prod_type] at h
    exact h
  have h3 (i j k l) : ν i j k l ≤ w j * w k * w l := by
    refine triple_bound (E i j k l) (fun u => (u.1+u.2.1,u.2.2,u.2.2+u.2.1))
      (F j) (F k) (F l) ?_ (fun _ h => ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩)
    rintro ⟨x,h,z⟩ ⟨x',h',z'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e,rfl,e'⟩ := e
    rw [add_left_cancel e'] at e ⊢
    rw [add_right_cancel e]
  have h4 (i j k l) : ν i j k l ≤ w i * w k * w l := by
    refine triple_bound (E i j k l) (fun u => (u.1,u.2.2,u.2.2+u.2.1))
      (F i) (F k) (F l) ?_ (fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.1⟩)
    rintro ⟨x,h,z⟩ ⟨x',h',z'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,e⟩ := e
    rw [add_left_cancel e]
  have h5 (i j k l) : ν i j k l ≤ w i * w j * w l := by
    refine triple_bound (E i j k l) (fun u => (u.1,u.1+u.2.1,u.2.2+u.2.1))
      (F i) (F j) (F l) ?_ (fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩)
    rintro ⟨x,h,z⟩ ⟨x',h',z'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,e,e'⟩ := e
    rw [add_left_cancel e] at e' ⊢
    rw [add_right_cancel e']
  have h6 (i j k l) : ν i j k l ≤ w i * w j * w k := by
    refine triple_bound (E i j k l) (fun u => (u.1,u.1+u.2.1,u.2.2))
      (F i) (F j) (F k) ?_ (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    rintro ⟨x,h,z⟩ ⟨x',h',z'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,e,rfl⟩ := e
    rw [add_left_cancel e]
  obtain ⟨W,hW,hr,hm⟩ := hC hn lab w ν Subtype.val_injective
    (fun _ => (Cube.pr_range _).1) h1 (fun _ _ _ _ => (Cube.pr_range _).1)
    hzero h2 h3 h4 h5 h6
  refine ⟨W,?_,hr,?_⟩
  · intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hW hk)
    exact i.property
  · apply hm.trans
    apply le_of_eq
    apply Eq.trans _ (event_prob A q (fun i => lab i ∈ W))
    exact sum_congr rfl fun i _ => by by_cases h : lab i ∈ W <;> simp [h]; rfl

#print axioms weighted_graph
end Cyclic.Sharp.Select
