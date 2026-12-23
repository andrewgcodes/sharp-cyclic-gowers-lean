import OrdersApexCarrySum

/-! Keep a separate copy of the lower generators for each summand of
the translation error. Each integer coefficient is then one product,
with bit size bounded by the sum of the two bit budgets. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Nil Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k e B L M d : ℕ} {G : Model d} {H J I R : Type} [AddCommGroup H] [AddCommGroup J]

theorem rows_product [Fintype I] [Fintype R] {c : Params k H} {F : R → H → ℝ}
    (a : Word k → I → ℤ) (ha : ∀ t i, |a t i| ≤ (2:ℤ)^M)
    (E : Word k → I → ℝ)
    (he : ∀ t i, ∃ z : R → ℤ, (∀ j, |z j| ≤ (2:ℤ)^L) ∧
      E t i = ∑ j, (z j:ℝ) * F j (slot t c)) (hB : M+L ≤ B) :
    Rows B (fun j : I × R => F j.2) c (∑ t, ∑ i, (a t i:ℝ) * E t i) := by
  choose z hz hh using he
  refine ⟨fun t j => a t j.1 * z t j.1 j.2,?_,?_⟩
  · intro t j
    rw [abs_mul]
    refine (mul_le_mul (ha _ _) (hz _ _ _) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hB
  simp only [hh,mul_sum,Fintype.sum_prod_type,Int.cast_mul,mul_assoc]

def weights (G : Model d) (n : Word k → Bin.Index G → ℤ) (w : Word k → ℤ) (t : Word k) :
    Option (Bin.Index G) → ℤ
  | none => -w t
  | some i => -((-1:ℤ)^t.card) * trim G (n t) i

lemma weights_bound (n : Word k → Bin.Index G → ℤ) (w : Word k → ℤ)
    (hn : ∀ t i, |n t i| ≤ (2:ℤ)^M) (hw : ∀ t, |w t| ≤ (2:ℤ)^M) :
    ∀ t i, |weights G n w t i| ≤ (2:ℤ)^M := by
  intro t i
  cases i with
  | none => simpa only [weights,abs_neg] using hw t
  | some i =>
    rw [weights,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,trim]
    split
    · rw [abs_zero];positivity
    exact hn t i

lemma weights_eq (n : Word k → Bin.Index G → ℤ) (w : Word k → ℤ)
    (t : Word k) (Q : Bin.Index G) (g r : Vec d) :
    (∑ i, (weights G n w t i:ℝ) * residual G (i.getD Q) g r) =
      -(w t:ℝ) * residual G Q g r -
        (-1:ℝ)^t.card * ∑ i, (trim G (n t) i:ℝ) * residual G i g r := by
  rw [Fintype.sum_option,sub_eq_add_neg,← neg_mul,mul_sum]
  simp only [weights,Option.getD,Int.cast_neg,Int.cast_pow,Int.cast_one,Int.cast_mul,mul_assoc]

theorem witness_rows {Q : Bin.Index G} (hQ : Bin.grade G Q = G.step)
    (hk : G.step ≤ k-1) (hk' : 1 ≤ k) {ρ : J →+ H} {r : H → Vec d} {v : H → ℝ}
    {Z : J → ℝ} (hZ : Trans.Witness G Q (k-1) k M (r ∘ ρ) (v ∘ ρ) Z)
    [Fintype R] (F : R → H → ℝ)
    (hl : ∀ i y γ, integral γ → ‖γ‖ ≤ (2:ℝ)^M →
      ∃ z : R → ℤ, (∀ j, |z j| ≤ (2:ℤ)^L) ∧
        residual G i (G.mul (r y) γ) (r y) = ∑ j, (z j:ℝ) * F j y)
    (hB : M+L ≤ B)
    (x : Params k J) (c : Params k H) (hx : ∀ t, ρ (slot t x) = slot t c)
    (w : Word k → ℤ) (hw : ∀ t, |w t| ≤ (2:ℤ)^M) (hs : Star G.step w v c) :
    Rows B (fun j : Option (Bin.Index G) × R => F j.2) c
      (weighted (fun y => Bin.mon Q.val (r y)) c w - alt (fun t => Z (slot t x))) := by
  obtain ⟨g,V,γ,W,hg,hV,hdata⟩ := hZ.2 x.2 x.1
  have he (t : Word k) : ρ (affine x.2 x.1 t) = slot t c := hx t
  simp only [Function.comp_apply,he] at hdata
  choose n hn using fun t => (hdata t).2.2.2.1
  have hn' (t i) : |n t i| ≤ (2:ℤ)^M := by
    have h := (hdata t).2.2.2.2.1 i
    rw [hn] at h
    exact_mod_cast h
  have ht : (fun t => Z (slot t x)) =
      fun t => Quant.read G (V t) 0 + Quant.read G (W t) (g t) :=
    funext fun t => (hdata t).2.2.2.2.2.2.2
  let p := fun t => r (slot t c)
  have hcarry := cube_identity (r := p) hk (by omega) hQ hg hV n hn
    (fun t => v (slot t c)) w (fun t => (hdata t).2.2.2.2.2.2.1) hs
  rw [ht,weighted,hcarry]
  simp_rw [← weights_eq]
  apply rows_product (weights G n w) (weights_bound n w hn' hw)
    (fun t i => residual G (i.getD Q) (g t) (p t)) _ hB
  intro t i
  obtain ⟨hi,_,hγ,_,_,hr,_⟩ := hdata t
  have hh : G.mul (r (slot t c)) (G.inv (γ t)) = g t := by
    rw [hr,G.assoc,G.mul_inv,G.mul_zero]
  have h := hl (i.getD Q) (slot t c) (G.inv (γ t)) (G.inv_integral hi) hγ
  rw [hh] at h
  exact h

#print axioms weights_eq
#print axioms witness_rows
end Cyclic.Orders.Agreement.Carry
end
