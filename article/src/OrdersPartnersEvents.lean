import OrdersPartnersKL

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω H : Type} [Fintype Ω] [Fintype H] {μ ν : Law Ω}

lemma event_lower (h : sublaw μ ν) (X : Ω → H) {A : H → Prop}
    (ha : ∀ x, 0 < μ.mass x → A (X x)) :
    -Real.log (ν.probability (fun x => A (X x))) ≤ divAt μ ν X := by
  have hs (y) (hy : 0 < (μ.map X).mass y) : A y := by
    obtain ⟨x,hx,rfl⟩ := (μ.map_support X y).mp hy
    exact ha x hx
  simpa only [Law.probability,Law.avg_map,divAt] using!
    (μ.map X).KL_support (ν.map X) (h.map X) A hs

theorem Contract.pair_event {m : ℕ} {X : Fin m → Ω → H} {α : ℝ}
    (hc : Contract ν X α) (ha : 0 ≤ α) {i j : Fin m} (hij : i ≠ j) (A B : H → Prop) :
    ν.probability (fun x => A (X i x) ∧ B (X j x)) ≤
      (ν.probability (fun x => A (X i x)) * ν.probability (fun x => B (X j x))) ^ α := by
  let E := fun x => A (X i x) ∧ B (X j x)
  let P := ν.probability (fun x => A (X i x))
  let Q := ν.probability (fun x => B (X j x))
  change ν.probability E ≤ (P*Q)^α
  by_cases he : 0 < ν.probability E
  · have hp : 0 < P := he.trans_le (ν.probability_mono fun _ h => h.1)
    have hq : 0 < Q := he.trans_le (ν.probability_mono fun _ h => h.2)
    have hs : sublaw (ν.given E) ν := fun _ hx => (ν.given_support E he hx).2
    have hA : -Real.log P ≤ divAt (ν.given E) ν (X i) :=
      event_lower hs (X i) (A := A) (fun _ hx => (ν.given_support E he hx).1.1)
    have hB : -Real.log Q ≤ divAt (ν.given E) ν (X j) :=
      event_lower hs (X j) (A := B) (fun _ hx => (ν.given_support E he hx).1.2)
    have hh := (mul_le_mul_of_nonneg_left (add_le_add hA hB) ha).trans (hc _ hs i j hij)
    rw [ν.given_KL E he] at hh
    rw [Real.rpow_def_of_pos (mul_pos hp hq), Real.log_mul hp.ne' hq.ne', ← Real.log_le_iff_le_exp he]
    linarith
  · have hp : 0 ≤ P := ν.le_avg fun _ _ => by split <;> norm_num
    have hq : 0 ≤ Q := ν.le_avg fun _ _ => by split <;> norm_num
    exact (le_of_not_gt he).trans (Real.rpow_nonneg (mul_nonneg hp hq) _)

/-- The logarithmic loss is in n, and does not depend on the size of any alphabet. -/
theorem slot_support [Nonempty Ω] [Nonempty H] {X : Ω → H} {C n : ℕ}
    (hX : (Law.unif Ω).map X = Law.unif H) (hkl : ν.KL (Law.unif Ω) ≤ (C:ℝ)*n) :
    eps (2*C*n) ≤ Cube.pr (fun x => 0 < (ν.map X).mass x) := by
  let A := fun x => 0 < (ν.map X).mass x
  have ha : 0 < Cube.pr A := by
    obtain ⟨x,hx,_⟩ := (ν.map X).low_value (fun _ => 0) 1 (by simp)
    exact (Law.unif H).prob_pos A (Law.unif_positive x) hx
  have h := divAt_le (sublaw_unif ν) X
  rw [divAt,hX] at h
  have hl : -Real.log (Cube.pr A) ≤ (C:ℝ)*n :=
    ((ν.map X).KL_support (Law.unif H) (sublaw_unif _) A (fun _ h => h)).trans (h.trans hkl)
  have ht : 1 ≤ 2 * Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at he
    linarith
  change eps (2*C*n) ≤ Cube.pr A
  apply (Real.log_le_log_iff (by unfold eps; positivity) ha).mp
  rw [eps,one_div,Real.log_inv,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (C:ℝ)*n by positivity)]

#print axioms Contract.pair_event
#print axioms slot_support

end Cyclic.Orders
end
