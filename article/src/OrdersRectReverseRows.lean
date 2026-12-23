import OrdersRectReverseBasis
import OrdersCoordVariableDefs
import OrdersControlReverseDefs
import OrdersUnitsMobius

/-! Integral rows at actual vertices. The signed moment inversion
acts on the common terms only. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Reverse
open Finset Variable
open Moments (sign diff)
open scoped Classical
set_option autoImplicit false

variable {H : Type} {k d e L M : ℕ}

lemma bounded_sum (a : Word k → ℤ) (ha : ∀ w, |a w| ≤ (2:ℤ)^L) :
    |∑ w, a w| ≤ (2:ℤ)^(L+k) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun w _ => ha w)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,pow_add]
  push_cast
  ring

lemma row_bound {z : Word k → Fin d → ℤ} (hz : ∀ w i, |z w i| ≤ (2:ℤ)^L)
    (u : Word k) (i : Fin d) : |row z u i| ≤ (2:ℤ)^(L+k) := by
  simp only [row,Finset.sum_apply,ite_apply,Pi.zero_apply]
  exact bounded_sum _ (fun w => by split; exact hz w i; simp)

lemma row_read (F : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (u : Word k) :
    row (fun w => read F (z w)) u = read F (row z u) := by
  funext y
  simp only [row,Finset.sum_apply,ite_apply,Pi.zero_apply,read,Int.cast_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : u ⊆ w <;> simp [hw]

variable [AddCommGroup H] {c : Params k H} {P : Fin d → H → ℝ} {v : ℝ}

def Slots (L : ℕ) (P : Fin d → H → ℝ) (c : Params k H) (v : ℝ) :=
  ∃ z : Word k → Fin d → ℤ, (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧
    v = ∑ w, read P (z w) (slot w c)

lemma Slots.mono (h : Slots L P c v) (hl : L ≤ M) : Slots M P c v := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,fun w i => (hz w i).trans (pow_le_pow_right₀ (by norm_num) hl),he⟩

lemma Slots.left (h : Slots L P c v) (R : Fin e → H → ℝ) :
    Slots L (Fin.append P R) c v := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨fun w => Fin.append (z w) 0,?_,?_⟩
  · intro w i
    cases i using Fin.addCases <;> simp [hz]
  rw [he]
  apply sum_congr rfl
  intro w _
  simp [read,Fin.sum_univ_add]

lemma Slots.right (h : Slots L P c v) (R : Fin e → H → ℝ) :
    Slots L (Fin.append R P) c v := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨fun w => Fin.append 0 (z w),?_,?_⟩
  · intro w i
    cases i using Fin.addCases <;> simp [hz]
  rw [he]
  apply sum_congr rfl
  intro w _
  simp [read,Fin.sum_univ_add]

lemma Slots.face {f : H → ℝ} (hf : ∀ x, entry L P x (f x)) (u : Word k) :
    Slots L P c (diff u f c) := by
  choose z hz he using hf
  refine ⟨fun w i => if w ⊆ u then sign w * z (slot w c) i else 0,?_,?_⟩
  · intro w i
    dsimp only
    split
    · simpa [sign] using hz (slot w c) i
    · simp
  rw [Moments.diff,Moments.signed,show u.powerset = univ.filter (fun w => w ⊆ u) by ext; simp,
    sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ⊆ u
  · simp only [hw,if_true,he,read,sign,zsmul_eq_mul,Int.cast_mul,mul_sum,mul_assoc]
  · simp [hw,read]

lemma Slots.signed_sum {f : Word k → ℝ} (hf : ∀ u, Slots L P c (f u)) :
    Slots (L+k) P c (∑ u, sign u • f u) := by
  unfold Slots at hf
  choose z hz he using hf
  refine ⟨fun w i => ∑ u, sign u * z u w i,fun w i => ?_,?_⟩
  · exact bounded_sum _ (fun u => by simpa [sign] using hz u w i)
  simp only [he,zsmul_eq_mul,read,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_assoc]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]

lemma lower_hit {F : Fin e → H → ℝ} {T : H → H → ℝ}
    {z : Word k → Fin e → ℤ} (he : ReverseEq F z (fun w => T (slot w c)) c)
    (h : ∀ u, Slots L P c (diff u (read F (row z u)) c)) :
    ReverseHit k (L+k) P T c := by
  obtain ⟨a,ha,he'⟩ := Slots.signed_sum h
  have hx := expansion_row (fun w => read F (z w)) c
  change (∑ w, read F (z w) (slot w c)) =
      ∑ u, sign u • diff u (row (fun w => read F (z w)) u) c at hx
  simp only [row_read,he'] at hx
  refine ⟨a,ha,?_⟩
  unfold ReverseEq at he ⊢
  rw [sum_add_distrib] at he ⊢
  unfold read at hx
  rwa [← hx]

#print axioms lower_hit
end Cyclic.Orders.Agreement.Reverse
end
