import OrdersNetworkSums

/-! Charge each monochromatic pair to triples containing that pair.
A mixed-colour triple has just one such pair, which receives all
three units. A monochromatic triple distributes one unit per pair.
Using the complementary divergence avoids counting the missed lines. -/
noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}

def Balanced (χ : I → Bool) :=
  ∀ a, 3 * (univ.filter (fun b => χ a = χ b)).card ≤ 2 * Fintype.card I

def share (χ : I → Bool) (a c : I) : ℝ := if χ a = χ c then 1 else 3

def account (χ : I → Bool) (q : I → I → ℝ) (a b c : I) : ℝ :=
  share χ a c * q a b

lemma share_sum (χ : I → Bool) (a : I) :
    ∑ c, share χ a c = 3 * size I - 2 * ((univ.filter (fun b => χ a = χ b)).card:ℝ) := by
  have he (c) : share χ a c = 3 - (if χ a = χ c then 2 else 0) := by
    unfold share
    split <;> norm_num
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,card_univ,nsmul_eq_mul,size]
  ring

lemma priced (hn : 10 ≤ size I) {χ : I → Bool} (hc : Balanced χ) {a b : I} (hab : a ≠ b)
    (hs : χ a = χ b) (q : I → I → ℝ) (hq : 0 ≤ q a b) :
    q a b ≤ price I * ∑ c, clearEnds (account χ q) a b c := by
  have hh : 3 * ((univ.filter (fun b => χ a = χ b)).card:ℝ) ≤ 2 * size I := by
    unfold size
    exact_mod_cast hc a
  rw [clear_sum _ hab,account,account]
  simp only [account,← sum_mul,share_sum,show share χ a a = 1 by simp [share],
    show share χ a b = 1 by simp [share,hs],one_mul]
  generalize ((univ.filter (fun b => χ a = χ b)).card:ℝ) = t at *
  have hprice : 1 ≤ price I * (3 * size I - 2 * t - 2) := by
    rw [price,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 30 * (size I - 2))]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right hprice hq]

lemma account_lower (hn : 10 ≤ size I) {χ : I → Bool} (hc : Balanced χ)
    (q : I → I → ℝ) (hq : ∀ a b, 0 ≤ q a b) (hd : ∀ a, q a a = 0)
    (hz : ∀ a b, χ a ≠ χ b → q a b = 0) :
    pairs q ≤ price I * triples (clearEnds (account χ q)) := by
  simp only [pairs,triples,mul_sum]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases hab : a = b
  · subst b; simp [clearEnds,account,hd]
  by_cases hs : χ a = χ b
  · rw [← mul_sum]
    exact priced hn hc hab hs q (hq a b)
  simp [clearEnds,account,hz a b hs]

omit [Fintype I] in
lemma shares_point {χ : I → Bool} {q : I → I → ℝ} (hz : ∀ a b, χ a ≠ χ b → q a b = 0)
    {a b c : I} {z : ℝ} (hab : q a b ≤ z) (hac : q a c ≤ z) (hbc : q b c ≤ z) :
    sides (account χ q) a b c ≤ 3*z := by
  by_cases ab : χ a = χ b
  · by_cases ac : χ a = χ c
    · simp only [sides,account,share,if_pos ab,if_pos ac,if_pos ab.symm]
      linarith
    have bc : χ b ≠ χ c := fun h => ac (ab.trans h)
    simp only [sides,account,share,if_neg ac,hz a c ac,hz b c bc,mul_zero,add_zero]
    linarith
  by_cases ac : χ a = χ c
  · have bc : χ b ≠ χ c := fun h => ab (ac.trans h.symm)
    simp only [sides,account,share,if_neg ab,hz a b ab,hz b c bc,mul_zero,add_zero,zero_add]
    linarith
  simp only [sides,account,share,if_neg (Ne.symm ab),hz a b ab,hz a c ac,mul_zero,zero_add]
  linarith

theorem charge (hn : 10 ≤ size I) {χ : I → Bool} (hc : Balanced χ)
    (q : I → I → ℝ) (g : I → I → I → ℝ)
    (hq : ∀ a b, 0 ≤ q a b) (hd : ∀ a, q a a = 0)
    (hz : ∀ a b, χ a ≠ χ b → q a b = 0) (hg : ∀ a b c, 0 ≤ g a b c)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      q a b ≤ g a b c ∧ q a c ≤ g a b c ∧ q b c ≤ g a b c) :
    pairs q ≤ price I * triples g := by
  refine (account_lower hn hc q hq hd hz).trans
    (mul_le_mul_of_nonneg_left ?_ (price_pos hn).le)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← triples_sides,← triples_scale]
  apply triples_mono
  intro a b c
  by_cases hrep : a = b ∨ a = c ∨ b = c
  · rw [sides_off _ (by simp [account,hd]) hrep]
    exact mul_nonneg (by norm_num) (hg a b c)
  push Not at hrep
  rw [sides_on _ hrep.1 hrep.2.1 hrep.2.2]
  obtain ⟨hab,hac,hbc⟩ := h a b c hrep.1 hrep.2.1 hrep.2.2
  exact shares_point hz hab hac hbc

def slots (I : Type) [Fintype I] : ℝ := 2 * size I * size I

lemma bound (hn : 10 ≤ size I) {χ : I → Bool} (hc : Balanced χ)
    (f : I → I → ℝ) (g : I → I → I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ a, f a a = 0) (hg : ∀ a b c, 0 ≤ g a b c)
    (hz : ∀ a b, χ a ≠ χ b → f a b ≤ 2*δ)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      f a b ≤ δ + g a b c ∧ f a c ≤ δ + g a b c ∧ f b c ≤ δ + g a b c) :
    pairs f ≤ slots I * δ + price I * triples g := by
  let q := fun a b => max 0 (f a b - 2*δ)
  have hq : pairs q ≤ price I * triples g := by
    refine charge hn hc q g (fun _ _ => le_max_left _ _) ?_ ?_ hg ?_
    · intro a
      exact max_eq_left (by rw [hf];linarith)
    · intro a b hab
      exact max_eq_left (sub_nonpos.mpr (hz a b hab))
    intro a b c hab hac hbc
    obtain ⟨h₁,h₂,h₃⟩ := h a b c hab hac hbc
    exact ⟨max_le (hg _ _ _) (by linarith),max_le (hg _ _ _) (by linarith),
      max_le (hg _ _ _) (by linarith)⟩
  calc
    pairs f ≤ pairs (fun a b => 2 * δ + q a b) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      exact sub_le_iff_le_add'.mp (le_max_right _ _)
    _ = slots I * δ + pairs q := by
      simp only [pairs,slots,size,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add le_rfl hq

#print axioms charge
#print axioms bound
end Charge
end Cyclic.Orders
end
