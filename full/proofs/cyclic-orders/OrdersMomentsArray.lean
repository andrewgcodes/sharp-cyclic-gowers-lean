import OrdersMomentsSupport

/-! Reconstructing every ordinary coefficient and obtaining the shared
Boolean testing identity on the very same cubes. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k e : ℕ} {H J A : Type} [AddCommGroup H] [AddCommGroup A]

def vertexCoeff (e : ℕ) (t : Word k) (α : Multi k) :=
  if supp α ⊆ t then multi e α else 0

def Represents (e : ℕ) (a : Multi k → A) (w : Word k → A) :=
  ∀ α, degree α ≤ e → e.factorial • a α = ∑ t, vertexCoeff e t α • w t

lemma representation {a : Multi k → A} {w : Word k → A} (ha : Admits e a)
    (hw : ∀ u, moment u w = supportCoeff e a u) : Represents e a w := by
  intro α h
  rw [← recover_coeff h,collapse ha h,← hw,moment,smul_sum,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : supp α ⊆ t <;> simp [vertexCoeff,ht]

omit [AddCommGroup H] in
lemma support_bound {a : Params k H → Multi k → J → ℤ} {B : ℝ} (hb : 0 ≤ B)
    (ha : ∀ c α, degree α ≤ e → ∀ j, |(a c α j : ℝ)| ≤ B)
    (u : Word k) (c : Params k H) (j : J) :
    |(supportTable e a u c j : ℝ)| ≤ e.factorial * B := by
  unfold supportTable supportCoeff
  split
  next hu =>
    have h := (degree_square u).le.trans hu
    simp only [normCoeff,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
      abs_mul,Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr (mass_le h)) (ha c _ h j) (abs_nonneg _) (by positivity)
  next =>
    simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
    positivity

def finalCost (k : ℕ) : ℝ := k + volume k * commonCost k

theorem formal_recovery [Fintype H] {a : Params k H → Multi k → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Formal e a η) (hb : 0 ≤ B)
    (hm : ∀ c α, degree α ≤ e → ∀ j, |(a c α j : ℝ)| ≤ B) (hs : Small k η) :
    ∃ (w : Params k H → Word k → J → ℤ) (f : H → J → ℝ),
      (∀ c t j, |(w c t j : ℝ)| ≤ volume k * (e.factorial * B)) ∧
      Primitive k (min e k) (e.factorial * B) f ∧
      pr (fun c => ¬(Represents e (a c) (w c) ∧ Matches e (w c) f c)) ≤ finalCost k * η := by
  obtain ⟨w,f,hw,hsz,hf,hg⟩ := boolean_recovery hη (formal_laws ha) (by positivity)
    (support_bound hb hm) hs
  refine ⟨w,f,hsz,hf,?_⟩
  rw [finalCost,add_mul]
  refine combine (admits_prob ha) hg ?_
  intro c h₁ h₂
  exact not_not.mpr ⟨representation (not_not.mp h₁) (hw c),not_not.mp h₂⟩

#print axioms formal_recovery
end Cyclic.Orders.Moments
end
