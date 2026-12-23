import OrdersMomentsRows
import OrdersMomentsEvaluate

/-! Freezing split patterns and passing from the original array to the
bounded list of actual weak rows and the common upper-face primitive. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e B : ℕ} {H P X : Type} [AddCommGroup H] [Fintype H] [Fintype P]
  [Nonempty P]

def frequent [Fintype X] [Nonempty X] (V : X → Prop) (label : X → P) (η : ℝ) (x : X) :=
  V x ∧ η / Counting.size P ≤ pr (fun y => V y ∧ label y = label x)

lemma rare [Fintype X] [Nonempty X] (V : X → Prop) (label : X → P) (η : ℝ) (hη : 0 ≤ η) :
    pr (fun x => V x ∧ ¬frequent V label η x) ≤ η := by
  let Q := fun p : P => fun x => V x ∧ label x = p
  let R := fun p x => Q p x ∧ pr (Q p) < η / Counting.size P
  have hs := Counting.size_pos P
  have hr (p : P) : pr (R p) ≤ η / Counting.size P := by
    by_cases h : pr (Q p) < η / Counting.size P
    · exact (pr_mono fun _ hx => hx.1).trans h.le
    · have he : R p = fun _ => False := by ext; simp [R,h]
      rw [he,Gowers.pr_expect]
      simpa using div_nonneg hη hs.le
  refine (pr_mono ?_).trans ((pr_union_bound hr).trans_eq (mul_div_cancel₀ _ hs.ne'))
  intro x hx
  exact ⟨label x,⟨hx.1,rfl⟩,lt_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)⟩

def valid (V : Params k H → Prop) (i : Fin k) (z : Params k H × H) :=
  V (grow i z.1 z.2) ∧ V z.1 ∧ V (tail i z.1 z.2)

def pattern (label : Params k H → P) (i : Fin k) (z : Params k H × H) : P × P × P :=
  (label (grow i z.1 z.2),label z.1,label (tail i z.1 z.2))

def retain (V : Params k H → Prop) (label : Params k H → P) (η : ℝ)
    (i : Fin k) (c : Params k H) (t : H) :=
  frequent (valid V i) (pattern label i) η (c,t)

lemma retain_prob {V : Params k H → Prop} (label : Params k H → P)
    {η : ℝ} (hη : 0 ≤ η) (hv : pr (fun c => ¬V c) ≤ η) (i : Fin k) :
    pr (fun z : Params k H × H => ¬retain V label η i z.1 z.2) ≤ 4*η := by
  have hvalid : pr (fun z => ¬valid V i z) ≤ η + (η + η) := by
    have ht := (pr_tail i (fun c => ¬V c)).le.trans hv
    have hc := (pr_pad (fun c => ¬V c) H).le.trans hv
    have hg := (pr_grow i (fun c => ¬V c)).le.trans hv
    have h₁ := (union_bound _ _).trans (add_le_add hc ht)
    refine combine hg h₁ ?_
    intro z hx hy hz
    exact hz ⟨not_not.mp hx,not_not.mp (not_or.mp hy).1,not_not.mp (not_or.mp hy).2⟩
  rw [show 4*η = η + (η+η) + η by ring]
  exact combine hvalid (rare (valid V i) (pattern label i) η hη)
    fun _ hx hy hz => hy ⟨not_not.mp hx,hz⟩

lemma Removal.expand_row {S : Set (Row d)} (D : Removal e B S) {a : Multi k → Row d}
    {w : Word k → Row d} (h : Represents e (D.L ∘ a) w)
    (α : Multi k) (hα : degree α ≤ e) :
    e.factorial • ((D.D : ℤ) • a α) =
      (∑ t, vertexCoeff e t α • w t) +
      e.factorial • ∑ i, D.coeff (a α) i • (D.basis i).1 := by
  rw [D.split,smul_add,← h α hα]; rfl

theorem retained_recovery {V : Params k H → Prop} (label : Params k H → P)
    {a : Params k H → Multi k → Row d} {η : ℝ} (hη : 0 ≤ η) (hv : pr (fun c => ¬V c) ≤ η)
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B)
    (hs : Small k (4*η)) :
    ∃ (D : Removal e B (Rows e a (retain V label η)))
      (w : Params k H → Word k → Row d) (f : H → Fin d → ℝ),
      (∀ c t j, |(w c t j : ℝ)| ≤ volume k * (e.factorial * (projectBound e d B : ℝ))) ∧
      Primitive k (min e k) (e.factorial * (projectBound e d B : ℝ)) f ∧
      pr (fun c => ¬(Represents e (D.L ∘ a c) (w c) ∧ Matches e (w c) f c)) ≤
        finalCost k * (4*η) := by
  obtain ⟨D⟩ := remove (retain V label η) ha
  refine ⟨D,?_⟩
  apply formal_recovery (by positivity) (D.formal (retain_prob label hη hv))
    (Nat.cast_nonneg _) _ hs
  intro c α hα j
  have h := D.size (a c α) (ha c α hα) j
  simpa using (Nat.cast_le (α := ℝ)).mpr h

#print axioms retained_recovery
end Cyclic.Orders.Moments
end
