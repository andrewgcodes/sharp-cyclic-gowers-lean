import OrdersDescentNearSplit

/-! Sharp dependence on the dimension in the sup bound, and a fourth
moment bound depending only on the Boolean degree. -/
noncomputable section
namespace Cyclic.Orders.Near.Bonami
open Finset Completion
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ}

/-- Weighted Cauchy–Schwarz in the splitting bit. -/
lemma eval_step {D x y z M N : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hx : x^2 ≤ D^(k+1) * M) (hy : y^2 ≤ D^k * N)
    (hz : z = x+y ∨ z = x-y) :
    z^2 ≤ (D+1)^(k+1) * (M+N) := by
  have hc : D*z^2 ≤ (D+1)*(x^2 + D*y^2) := by
    rcases hz with rfl|rfl
    · nlinarith only [sq_nonneg (x-D*y)]
    · nlinarith only [sq_nonneg (x+D*y)]
  apply le_of_mul_le_mul_left _ hD
  calc
    _ ≤ _ := hc
    _ ≤ (D+1)*(D^(k+1)*M + D*(D^k*N)) :=
      mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left hy hD.le))
        (by positivity)
    _ = D*((D+1)*D^k*(M+N)) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [pow_succ' (D+1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le (by linarith) k)
          (by positivity)) (add_nonneg hM hN)) hD.le

/-- The squared point evaluation functional on degree at most `k`
has norm at most `(d+1)^k`. -/
theorem eval_bound (k d : ℕ) {f : Word d → ℝ} (hf : low (k+1) f) (w : Word d) :
    f w ^ 2 ≤ ((d:ℝ)+1)^k * second f := by
  induction d generalizing k with
  | zero =>
    have h : ∀ u : Word 0, f u = f w := fun u => congrArg f (Subsingleton.elim _ _)
    have he : second f = f w ^ 2 :=
      (expect_congr rfl fun u _ => congrArg (· ^ 2) (h u)).trans (Fintype.expect_const _)
    simp [he]
  | succ d ih =>
    cases k with
    | zero =>
      have h := constant_of_low hf
      simp [second,h]
    | succ k =>
      obtain ⟨g,h,hg,hh,he⟩ := split hf
      obtain ⟨u,hu⟩ := word_split w
      rw [Nat.cast_succ,second_split he]
      refine eval_step (by positivity) (second_nn g) (second_nn h)
        (ih (k+1) hg u) (ih k hh u)
        ?_
      rcases hu with rfl | rfl
      · exact Or.inl (he u).1
      · exact Or.inr (he u).2

lemma cross_bound (g h : Word d → ℝ)
    (hg : fourth g ≤ 9^(k+1) * (second g)^2)
    (hh : fourth h ≤ 9^k * (second h)^2) :
    (𝔼 u, g u ^ 2 * h u ^ 2) ≤ 3 * 9^k * second g * second h := by
  have hg' := second_nn g
  have hh' := second_nn h
  have hx : (𝔼 u, g u ^ 2 * h u ^ 2)^2 ≤ fourth g * fourth h := by
    have hr (u : Word d → ℝ) : (𝔼 w, (u w ^ 2)^2) = fourth u :=
      expect_congr rfl fun w _ => by ring
    rw [← hr g, ← hr h]
    exact expect_mul_sq_le_sq_mul_sq univ (fun u => g u ^ 2) (fun u => h u ^ 2)
  have hn : 0 ≤ fourth h := expect_nonneg fun _ _ => by positivity
  have ha : 0 ≤ 𝔼 u, g u ^ 2 * h u ^ 2 := expect_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  apply (sq_le_sq₀ ha (by positivity)).mp
  refine (hx.trans (mul_le_mul hg hh hn (by positivity))).trans_eq ?_
  rw [pow_succ]; ring

/-- The fourth moment form of Bonami's inequality. -/
theorem fourth_bound (k d : ℕ) {f : Word d → ℝ} (hf : low (k+1) f) :
    fourth f ≤ 9^k * (second f)^2 := by
  induction d generalizing k with
  | zero =>
    have h : ∀ u : Word 0, f u = f ∅ := fun u => congrArg f (Subsingleton.elim _ _)
    have he : fourth f = (second f)^2 := by simp [fourth,second,h, ← pow_mul]
    rw [he]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  | succ d ih =>
    cases k with
    | zero =>
      have h := constant_of_low hf
      simp [fourth,second,h, ← pow_mul]
    | succ k =>
      obtain ⟨g,h,hg,hh,he⟩ := split hf
      have h₁ := ih (k+1) hg
      have h₂ := ih k hh
      have h₃ := cross_bound g h h₁ h₂
      have h₄ : 0 ≤ 9^k * (second h)^2 := by positivity
      rw [fourth_split he, second_split he]
      rw [pow_succ] at h₁ ⊢
      linarith only [h₁,h₂,h₃,h₄]

#print axioms eval_bound
#print axioms fourth_bound
end Cyclic.Orders.Near.Bonami
end
