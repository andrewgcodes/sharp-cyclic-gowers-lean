import OrdersReturnVariableProject
import ShortLiftQuotient

/-! The three split identities on actual successful tests. Remove
the varying lower-order functions at the level of each whole moment,
before selecting any basis of discrepancies. -/
noncomputable section
namespace Cyclic.Orders.Agreement.RowReturn
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j d L n m r a b : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

open Moments (grow tail)
variable {D : ℕ} {P : Fin d → H → ℝ} {z : Rows k d H}
  {f : Params k H → Word k → H → ℝ} {B : Balls (H → ℝ)}

def combined (P : Fin d → H → ℝ) (z : Rows k d H) (f : Params k H → Word k → H → ℝ) :=
  fun c w => read P (z c w) + f c w

omit [AddCommGroup H] in
lemma combine_moment (u : Word k) (c : Params k H) :
    moment (combined P z f) u c = read P (moment z u c) + moment f u c := by
  simp only [combined,moment,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun w _ => by split <;> simp

omit [AddCommGroup H] in
lemma lower_moment (hf : ∀ c w, B.near 1 (f c w)) (u : Word k) (c : Params k H) :
    B.near (2^k) (moment f u c) := by
  have h := Short.Lift.sum_near B (fun w => if u ⊆ w then f c w else 0)
    (t := 1) (by intro w; split; exact hf c w; exact B.zero _) univ
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,mul_one] at h
  exact h

def radius (k D : ℕ) := D+(2^k+2^k+2^k)

omit [AddCommGroup H] in
lemma discard {a b c : R d} {g h u : H → ℝ}
    (hg : B.near (2^k) g) (hh : B.near (2^k) h) (hu : B.near (2^k) u)
    (he : B.near D (read P a + g - (read P b + h) - (read P c + u))) :
    B.near (radius k D) (read P (a-b-c)) := by
  rw [radius,map_sub,map_sub]
  convert B.minus he (B.minus (B.minus hg hh) hu) using 1
  abel

def rows (z : Rows k d H) (ok : Fin k → Params k H → H → Word k → Prop) : Set (R d) :=
  {x | ∃ i c b u, ok i c b u ∧
    ((i ∈ u ∧ x = moment z u (grow i c b) - moment z u (tail i c b)) ∨
      x = moment z u (grow i c b) - moment z u c - moment z (u.erase i) (tail i c b))}

def ok (j : ℕ) (B : Balls (H → ℝ)) (D : ℕ)
    (A : Params k H → Word k → H → ℝ) (i : Fin k) (c : Params k H) (b : H) (u : Word k) :=
  u.card ≤ j ∧ TestEq B D (moment A) i c b u

lemma rows_near (hf : ∀ c w, B.near 1 (f c w)) (x)
    (hx : x ∈ rows z (ok j B D (combined P z f))) :
    B.near (radius k D) (read P x) := by
  obtain ⟨i,c,b,u,⟨_,he⟩,hx⟩ := hx
  unfold TestEq at he
  simp only [combine_moment] at he
  have hm := lower_moment hf
  rcases hx with ⟨hi,rfl⟩|rfl
  · rw [if_pos hi] at he
    simpa only [map_zero,add_zero,sub_zero] using
      discard (P := P) (a := moment z u (grow i c b)) (b := moment z u (tail i c b))
        (c := 0) (D := D) (hm u (grow i c b)) (hm u (tail i c b))
        (B.zero (2^k)) (by simpa only [map_zero,add_zero,sub_zero] using he.1)
  · apply discard (hm u (grow i c b)) (hm u c) (hm (u.erase i) (tail i c b))
    by_cases hi : i ∈ u
    · rw [if_pos hi] at he
      exact he.2
    · rw [if_neg hi] at he
      rw [erase_eq_of_notMem hi]
      exact he

lemma rows_short {A : Fin k → Params k H → H → Word k → Prop}
    (hz : ∀ c w i, |z c w i| ≤ (2:ℤ)^L)
    (x) (hx : x ∈ rows z A) (j) : |x j| ≤ (2:ℤ)^bits k L := by
  obtain ⟨i,c,b,u,_,hx⟩ := hx
  let a := moment z u (grow i c b)
  have h₁ := moment_bound hz u (grow i c b) j
  rw [bits,pow_add _ (k+L) 2]
  rcases hx with ⟨_,rfl⟩|rfl
  · rw [Pi.sub_apply]
    apply (abs_sub _ _).trans
    linarith only [h₁,moment_bound hz u (tail i c b) j,abs_nonneg (a j)]
  · rw [Pi.sub_apply,Pi.sub_apply]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) le_rfl).trans
    linarith only [h₁,moment_bound hz u c j,moment_bound hz (u.erase i) (tail i c b) j,
      abs_nonneg (a j)]

lemma rows_laws [Fintype H] (π : R d →+ R d)
    (h : MetricLaws B D (moment (combined P z f)) j η)
    (hπ : ∀ x ∈ rows z (ok j B D (combined P z f)), π x = 0) :
    Moments.Laws (moment (fun c w => π (z c w))) j η := by
  intro i
  apply (pr_mono ?_).trans (h.split i)
  rintro ⟨c,b⟩ hbad hgood
  apply hbad
  intro u hu
  have hok : ok j B D (combined P z f) i c b u := ⟨hu,hgood u hu⟩
  have h₂ := hπ _ ⟨i,c,b,u,hok,Or.inr rfl⟩
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add'] at h₂
  simp only [Moments.Equation,moment_change]
  split
  next hi =>
    have h₁ := hπ _ ⟨i,c,b,u,hok,Or.inl ⟨hi,rfl⟩⟩
    rw [map_sub,sub_eq_zero] at h₁
    exact ⟨h₁,h₂⟩
  next hi =>
    rw [erase_eq_of_notMem hi] at h₂
    exact h₂

#print axioms rows_near
#print axioms rows_laws
end Cyclic.Orders.Agreement.RowReturn
end
