import GowersCS

/-! Iterated differencing along independent translation directions. At each step
one bounded factor is invariant, so it can be removed by Cauchy–Schwarz. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {V A : Type} [AddCommGroup V] [AddCommGroup A] [Fintype V] [Fintype A]
variable {β : Type} [Fintype β]

theorem cs_mean (f g : β → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  have h := complex_CS f (fun x => conj (g x))
  simp only [starRingEnd_apply, star_star, norm_star] at h
  apply h.trans
  apply mul_le_of_le_one_right (expect_nonneg (fun _ _ => sq_nonneg _))
  by_cases hn : Nonempty β
  · exact expect_le univ_nonempty fun x _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans_eq (one_pow _)
  · have : IsEmpty β := not_nonempty_iff.mp hn
    simp

theorem direction_invariant (r : A →+ V) (f g : V → ℂ)
    (hg : ∀ x t, g (x+r t) = g x) :
    (𝔼 x, f x * g x) = 𝔼 x, (𝔼 t, f (x+r t)) * g x := by
  simp only [expect_mul]
  rw [expect_comm]
  have he (t : A) : (𝔼 x, f (x+r t) * g x) = 𝔼 x, f x * g x :=
    Fintype.expect_equiv (Equiv.addRight (r t)) _ _ fun x => by
      change _ = f (x + r t) * g (x + r t)
      rw [hg]
  simp only [he, Fintype.expect_const]

theorem direction_sq (r : A →+ V) (f : V → ℂ) :
    (𝔼 t, 𝔼 x, delta (r t) f x) = ↑(𝔼 x, ‖𝔼 t, f (x+r t)‖ ^ 2) := by
  rw [Complex.ofReal_expect]
  have he (x : V) : (↑(‖𝔼 t, f (x+r t)‖ ^ 2) : ℂ) =
      𝔼 t, 𝔼 u, delta (r t) f (x+r u) := by
    rw [← expect_sq (fun t => f (x+r t))]
    simp only [delta, map_add, add_assoc]
  simp only [he]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun t _ => ?_
  conv_rhs => rw [expect_comm]
  have hx (u : A) : (𝔼 x, delta (r t) f (x+r u)) = 𝔼 x, delta (r t) f x :=
    Fintype.expect_equiv (Equiv.addRight (r u)) _ _ fun _ => rfl
  simp only [hx, Fintype.expect_const]

theorem direction_CS (r : A →+ V) (f g : β → V → ℂ)
    (hb : ∀ h x, ‖g h x‖ ≤ 1) (hg : ∀ h x t, g h (x+r t) = g h x) :
    ‖𝔼 h, 𝔼 x, f h x * g h x‖ ^ 2 ≤ ‖𝔼 h, 𝔼 t, 𝔼 x, delta (r t) (f h) x‖ := by
  have hid : (𝔼 h, 𝔼 x, f h x * g h x) = 𝔼 h, 𝔼 x, (𝔼 t, f h (x+r t)) * g h x :=
    expect_congr rfl (fun h _ => direction_invariant r _ _ (hg h))
  rw [hid]
  simp only [direction_sq r, ← Complex.ofReal_expect, Complex.norm_real]
  have he := cs_mean (fun p : β × V => 𝔼 t, f p.1 (p.2+r t)) (fun p => g p.1 p.2)
    (fun p => hb p.1 p.2)
  have hr (F : β × V → ℝ) : (𝔼 p, F p) = 𝔼 h, 𝔼 x, F (h,x) := by
    rw [← univ_product_univ, expect_product]
  rw [expect_prod, hr] at he
  exact he.trans (le_abs_self _)

section
omit [Fintype V] [Fintype A]

def boxDiff (r : Fin d → A →+ V) (s : Finset (Fin d)) (f : V → ℂ)
    (h : Fin d → A) (x : V) : ℂ :=
  ∏ w ∈ s.powerset, twist w.card (f (x+∑ j ∈ w, r j (h j)))

theorem boxDiff_mul (r : Fin d → A →+ V) (s : Finset (Fin d)) (f g : V → ℂ)
    (h : Fin d → A) (x : V) :
    boxDiff r s (fun x => f x * g x) h x = boxDiff r s f h x * boxDiff r s g h x := by
  simp only [boxDiff, twist_mul, prod_mul_distrib]

theorem boxDiff_bound (r : Fin d → A →+ V) (s : Finset (Fin d)) {g : V → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) (h : Fin d → A) (x : V) : ‖boxDiff r s g h x‖ ≤ 1 := by
  rw [boxDiff, norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by rw [norm_twist]; exact hg _

theorem boxDiff_invariant (r : Fin d → A →+ V) (s : Finset (Fin d)) {i : Fin d} {g : V → ℂ}
    (hg : ∀ x t, g (x+r i t) = g x) (h : Fin d → A) (x : V) (t : A) :
    boxDiff r s g h (x+r i t) = boxDiff r s g h x := by
  refine prod_congr rfl fun w _ => ?_
  rw [add_right_comm x, hg]

theorem boxDiff_update (r : Fin d → A →+ V) {s : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ s) (f : V → ℂ) (h : Fin d → A) (x : V) (t : A) :
    boxDiff r (insert i s) f (Function.update h i t) x = delta (r i t) (boxDiff r s f h) x := by
  have hs (w : Finset (Fin d)) (hw : w ∈ s.powerset) :
      (∑ j ∈ w, r j (Function.update h i t j)) = ∑ j ∈ w, r j (h j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi (mem_powerset.mp hw hj))]
  unfold delta boxDiff
  rw [prod_powerset_insert hi, map_prod]
  congr 1
  · exact prod_congr rfl fun w hw => by rw [hs w hw]
  · refine prod_congr rfl fun w hw => ?_
    have hn : i ∉ w := fun he => hi (mem_powerset.mp hw he)
    rw [sum_insert hn, Function.update_self, hs w hw, card_insert_of_notMem hn,
      twist_succ, add_assoc]

end

theorem directions_iter (r : Fin d → A →+ V) (f : V → ℂ) (g : Fin d → V → ℂ)
    (hb : ∀ i x, ‖g i x‖ ≤ 1) (hg : ∀ i x t, g i (x+r i t) = g i x)
    (s : Finset (Fin d)) :
    ‖𝔼 x, f x * ∏ i, g i x‖ ^ (2^s.card) ≤
      ‖𝔼 h, 𝔼 x, boxDiff r s (fun y => f y * ∏ i ∈ univ \ s, g i y) h x‖ := by
  induction s using Finset.induction_on with
  | empty => simp [boxDiff, twist]
  | @insert i s hi ih =>
    let F := fun y => f y * ∏ j ∈ univ \ insert i s, g j y
    have he : (fun y => f y * ∏ j ∈ univ \ s, g j y) = fun y => F y * g i y := by
      funext y
      have hs : univ \ s = insert i (univ \ insert i s) := by
        ext j
        by_cases hj : j = i <;> simp [hj,hi]
      rw [hs, prod_insert (by simp)]
      unfold F
      ring
    rw [he] at ih
    simp only [boxDiff_mul] at ih
    rw [card_insert_of_notMem hi, pow_succ, pow_mul]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2)
    apply le_trans (direction_CS (r i) (boxDiff r s F) (boxDiff r s (g i))
      (boxDiff_bound r s (hb i)) (boxDiff_invariant r s (hg i)))
    conv_rhs => rw [← expect_update i]
    simp only [boxDiff_update r hi]
    exact le_rfl

theorem directions (r : Fin d → A →+ V) (f : V → ℂ) (g : Fin d → V → ℂ)
    (hb : ∀ i x, ‖g i x‖ ≤ 1) (hg : ∀ i x t, g i (x+r i t) = g i x) :
    ‖𝔼 x, f x * ∏ i, g i x‖ ^ (2^d) ≤
    ‖𝔼 h : Fin d → A, 𝔼 x, cube (fun _ => f) (fun i => r i (h i)) x‖ := by
  simpa only [card_univ, Fintype.card_fin, sdiff_self, bot_eq_empty, prod_empty, mul_one, boxDiff,
    powerset_univ, cube, vertex] using directions_iter r f g hb hg univ

#print axioms directions
end Cyclic.Gowers
