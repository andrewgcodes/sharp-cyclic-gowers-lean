import OrdersDropDefs

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {a b l : ℕ}

lemma epos (k : ℕ) : 0 < eps k := by unfold eps; positivity
lemma emono (h : a ≤ b) : eps b ≤ eps a := by
  unfold eps
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
lemma eadd (a b : ℕ) : eps (a+b) = eps a * eps b := by
  simp [eps,pow_add,mul_comm]
lemma emul (a b : ℕ) : eps (a*b) = eps a ^ b := by
  simp [eps,pow_mul]
lemma ehalf (a : ℕ) : eps (a+1) = eps a / 2 := by rw [eadd]; simp [eps,div_eq_mul_inv]
lemma pr_exp (P : X → Prop) : pr P = 𝔼 x, (if P x then (1:ℝ) else 0) := by
  rw [pr_num,Counting.num_sum,expect_eq_sum_div_card,card_univ]; rfl

omit [Nonempty X] [Nonempty Y] in
lemma exp_pair (f : X × Y → ℝ) : (𝔼 w, f w) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ,expect_product]

lemma exp_subtype (P : X → Prop) [Nonempty {x // P x}] (f : X → ℝ) :
    (𝔼 x, if P x then f x else 0) = pr P * 𝔼 x : {x // P x}, f x := by
  rw [pr_exp,expect_eq_sum_div_card,expect_eq_sum_div_card,expect_eq_sum_div_card,
    ←sum_filter,←sum_filter, sum_const,nsmul_eq_mul,mul_one,
    sum_subtype (p:=P) (univ.filter P) (by simp) f]
  have h : (0:ℝ) < #(univ : Finset {x // P x}) := by
    exact_mod_cast card_pos.mpr univ_nonempty
  rw [← Fintype.card_subtype P, ← card_univ]
  field_simp

lemma freeze (P : X → Prop) (f : X → Y) (hY : Fintype.card Y ≤ 2^l)
    {k : ℕ} (h : eps k ≤ pr P) :
    ∃ y, eps (k+l) ≤ pr (fun x => P x ∧ f x = y) := by
  by_contra! bad
  have ha := pr_union (fun y x => P x ∧ f x = y)
  have hu := pr_mono (P:=P) (Q:=fun x => ∃ y, P x ∧ f x = y) fun x hx => ⟨_,hx,rfl⟩
  have hb := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => bad y)
  rw [sum_const,nsmul_eq_mul,card_univ] at hb
  have hc : (Fintype.card Y:ℝ) ≤ 2^l := by exact_mod_cast hY
  have hd := hb.trans_le (mul_le_mul_of_nonneg_right hc (epos _).le)
  rw [eadd,show eps l = 1 / 2^l from rfl] at hd
  have hm : (2:ℝ)^l * (eps k * (1 / 2^l)) = eps k := by field_simp
  rw [hm] at hd
  exact (lt_irrefl _) ((h.trans (hu.trans ha)).trans_lt hd)

lemma indep (P : X → Prop) (Q : Y → Prop) :
    pr (fun z : X × Y => P z.1 ∧ Q z.2) = pr P * pr Q := by
  rw [pr_exp,pr_exp,pr_exp,exp_pair,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  apply expect_congr rfl
  intro y _
  by_cases h : P x <;> simp [h]

lemma pruneExp (P : X → Y → Prop) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ pr (fun z : X × Y => P z.1 z.2)) :
    δ/2 ≤ pr (fun z : X × Y => P z.1 z.2 ∧ δ/2 ≤ pr (P z.1)) := by
  have hb : pr (fun z : X × Y => P z.1 z.2 ∧ ¬ δ/2 ≤ pr (P z.1)) ≤ δ/2 := by
    rw [pr_exp,exp_pair]
    apply expect_le univ_nonempty
    intro x _
    by_cases hx : δ/2 ≤ pr (P x)
    · simp [hx]
      linarith
    · simpa [hx,←pr_exp] using (le_of_not_ge hx)
  have := pr_subtract hd hb
  linarith only [this]

end Cyclic.Orders.Drop
end
