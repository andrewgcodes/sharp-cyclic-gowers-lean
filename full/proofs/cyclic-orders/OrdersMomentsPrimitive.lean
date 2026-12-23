import OrdersMomentsRepair

/-! Averaging the repaired integer cochain gives a real primitive.
The size estimate is coordinatewise, and equality holds jointly. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A J : Type} [AddCommGroup H] [AddCommGroup A]

lemma expand_exact {s : Word k} {r : Params k H → A}
    (h : ∀ i c b, Split s r i c b) (d : Word k) (c : Params k H) (t : Steps k H) :
    expand s d r c t = r c := by
  induction d using Finset.induction_on generalizing c t with
  | empty =>
    simp [expand,predict,signed,move,slot_eq,
      show ∀ t : Steps k H, mask ∅ t = 0 by intro t; ext; simp [mask]]
  | @insert i d hi ih =>
    rw [expand_insert s hi,ih,ih,h i c (t i),add_sub_cancel_right]

lemma predict_exact {s : Word k} {r : Params k H → A}
    (h : ∀ i c b, Split s r i c b) (c : Params k H) (t : Steps k H) :
    predict s r c t = r c := by
  simpa only [expand,inter_univ,show ∀ u : Steps k H, mask univ u = u by
    intro u; ext; simp [mask],add_sub_cancel] using expand_exact h univ c (t-c.1)

lemma signed_apply {B : Type} [AddCommGroup B] (s : Word k) (f : Word k → J → B) (j : J) :
    signed s f j = signed s (fun u => f u j) := by
  simp only [signed,Finset.sum_apply,Pi.smul_apply]

def castRow (v : J → ℤ) : J → ℝ := fun j => v j

lemma cast_signed (s : Word k) (f : Word k → J → ℤ) :
    castRow (signed s f) = signed s (fun u => castRow (f u)) := by
  ext j
  simp only [castRow,signed_apply]
  simp [signed,zsmul_eq_mul]

lemma signed_bound {s : Word k} {f : Word k → J → ℤ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u j, |(f u j : ℝ)| ≤ B) (j : J) : |(signed s f j : ℝ)| ≤ volume k * B := by
  rw [signed_apply,signed,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have ha (u : Word k) : |((((-1:ℤ)^u.card) • f u j : ℤ) : ℝ)| ≤ B := by
    simpa [zsmul_eq_mul,abs_mul,abs_pow] using h u j
  refine (sum_le_sum (s := s.powerset) fun u _ => ha u).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  rw [← size_word]
  exact Nat.cast_le.mpr (card_le_univ _)

lemma predict_size {s : Word k} {r : Params k H → J → ℤ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ c j, |(r c j : ℝ)| ≤ B) (c : Params k H) (t : Steps k H) (j : J) :
    |(predict s r c t j : ℝ)| ≤ volume k * B :=
  signed_bound hb (fun _ => h _) j

variable [Fintype H]

lemma signed_expect {X : Type} [Fintype X] (s : Word k) (f : X → Word k → ℝ) :
    (𝔼 x, signed s (f x)) = signed s (fun u => 𝔼 x, f x u) := by
  simp only [signed,zsmul_eq_mul,expect_sum_comm,← mul_expect]

def primitive (r : Params k H → J → ℤ) (x : H) : J → ℝ :=
  fun j => 𝔼 t, (r (t,x) j : ℝ)

lemma primitive_diff {s : Word k} {r : Params k H → J → ℤ}
    (h : ∀ i c b, Split s r i c b) (c : Params k H) :
    diff s (primitive r) c = castRow (r c) := by
  have h₁ (t : Steps k H) :
      signed s (fun u => castRow (r (move u c t))) = castRow (r c) := by
    rw [← cast_signed]
    exact congrArg castRow (predict_exact h c t)
  ext j
  have h₂ (t : Steps k H) :
      signed s (fun u => (r (move u c t) j : ℝ)) = castRow (r c) j := by
    rw [← h₁ t,signed_apply]
    rfl
  have ha : (𝔼 t : Steps k H, signed s (fun u => (r (move u c t) j : ℝ))) =
      castRow (r c) j := by simp only [h₂,Fintype.expect_const]
  rw [signed_expect s (fun t u => (r (move u c t) j : ℝ))] at ha
  rw [diff,signed_apply,← ha]
  apply signed_congr
  intro u _
  exact (Fintype.expect_equiv (Equiv.subRight (mask u c.1)) _ _ (fun _ => rfl)).symm

lemma primitive_size {r : Params k H → J → ℤ} {B : ℝ}
    (h : ∀ c j, |(r c j : ℝ)| ≤ B) (x : H) (j : J) : |primitive r x j| ≤ B := by
  apply (abs_expect_le _ _).trans
  exact expect_le univ_nonempty (fun _ _ => h _ _)

lemma volume_one (k : ℕ) : 1 ≤ volume k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem integer_cochain {s : Word k} {r : Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (hr : Approx s r η) (hb : 0 ≤ B) (hm : ∀ c j, |(r c j : ℝ)| ≤ B)
    (hsmall : k * (volume k * η) ≤ threshold k) :
    ∃ f : H → J → ℝ, (∀ x j, |f x j| ≤ volume k * (volume k * B)) ∧
      (∀ c, ∃ z : J → ℤ, diff s f c = castRow z) ∧
      pr (fun c => diff s f c ≠ castRow (r c)) ≤ repairCost k * η := by
  obtain ⟨W,v,R,hw,hv,he,ha⟩ := repair hη hr hsmall
  have hw' (c : Params k H) (j : J) : |(W c j : ℝ)| ≤ volume k * B := by
    rcases hw.form c.2 with h|⟨w,h⟩
    · rw [show W c = r c from h c.1]
      exact (hm c j).trans (le_mul_of_one_le_left hb (volume_one k))
    · rw [show W c = predict s r c w from h c.1]
      exact predict_size hb hm _ _ _
  refine ⟨primitive R,primitive_size ?_,fun c => ⟨R c,primitive_diff he c⟩,?_⟩
  · intro c j
    rw [hv]
    exact predict_size (mul_nonneg (volume_pos k).le hb) hw' _ _ _
  · exact (pr_mono (fun c hc hcr => hc ((primitive_diff he c).trans (congrArg castRow hcr)))).trans ha

#print axioms integer_cochain
end Cyclic.Orders.Moments
end
