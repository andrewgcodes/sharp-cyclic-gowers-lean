import OrdersNearFourDefs
import OrdersCoefficients
import OrdersDescentNPDiagonal
import OrdersLowerOne
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The bounded-alphabet route to exact real agreement. The common
denominator is absorbed in the linear readout. The integer coefficients
are bounded lifts of zero on a weight-one torus. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Agreement Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

theorem sparse_bounded_alphabet (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L : ℕ}, 2 ≤ n → n ≤ L →
      ∀ {H : Type} [AddCommGroup H] [Fintype H] (A : H → Prop) (q : H → ℝ),
      symbols A q ≤ 2^L → eps n ≤ Cube.pr (exactCube (d := k) A q) →
      ∃ (B : H → Prop) (f : H → ℝ), (∀ x, B x → A x) ∧
        eps (C*n) ≤ Cube.pr B ∧ NP (k-1) (L^C) f ∧ ∀ x, B x → q x = f x := by
  obtain ⟨c,hc,hh⟩ := Coefficients.exact_height k
  refine ⟨c+c,by omega,?_⟩
  intro n L hn hl H _ _ A q hs he
  obtain ⟨B,r,D,u,hB,hpr,hr,_,_,_,hfit⟩ := hh hn hl A q hs he
  have hb : 1 ≤ L^c := Nat.one_le_pow _ _ (by omega)
  obtain ⟨f,hf,hv⟩ := NP.diagonal_IBox (Q := fun i => (D:ℚ)⁻¹ • q (u i))
    (A := B) (f := q) hb hfit
  refine ⟨B,f,hB,(eps_le (Nat.mul_le_mul_right n (Nat.le_add_right c c))).trans hpr,
    (hf.degree (by omega : 1 ≤ k-1)).mono ?_,fun x hx => (hv x hx).symm⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hr

theorem sparse_small_primes (k a b E : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {p : ℕ} [Fact (Nat.Prime p)],
      Real.logb 2 (p:ℝ) ≤ (n:ℝ)^E →
      ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
      eps n ≤ Cube.pr (exactCube (d := k) A q) →
      ∃ (B : Domain p a b → Prop) (f : Domain p a b → ℝ), (∀ x, B x → A x) ∧
        eps (C*n) ≤ Cube.pr B ∧ NP (k-1) (n^C) f ∧ ∀ x, B x → q x = f x := by
  by_cases h : k = 1
  · subst k
    refine ⟨1,le_rfl,?_⟩
    intro n _ p _ _ A q he
    obtain ⟨v,hv⟩ := one_edge_class A q
    rw [one_mul]
    exact ⟨fun x => A x ∧ q x = v,fun _ => v,fun _ hx => hx.1,he.trans hv,
      NP.const _ _ _ _,fun _ hx => hx.2⟩
  obtain ⟨c,hc,hh⟩ := sparse_bounded_alphabet k (by omega)
  let e := E + (a*b+1)
  have he : 1 ≤ e := by unfold e;omega
  refine ⟨e*c,Nat.mul_pos he hc,?_⟩
  intro n hn p _ hp A q hq
  have hl : n ≤ n^e := Nat.le_self_pow (by omega) _
  have hp' : p ≤ 2^(n^E) := by
    have hpr : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have ht := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpr).mp hp
    rw [← Nat.cast_pow,Real.rpow_natCast] at ht
    exact_mod_cast ht
  have hs : symbols A q ≤ 2^(n^e) := by
    refine (card_image_le.trans (card_filter_le _ _)).trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
    refine (Nat.pow_le_pow_left hp' _).trans ?_
    rw [← pow_mul,show e = E + (a*b+1) from rfl,pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  obtain ⟨B,f,hB,hpr,hf,hv⟩ := hh hn hl A q hs hq
  rw [pow_mul]
  exact ⟨B,f,hB,(eps_le (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left c he))).trans hpr,hf,hv⟩

#print axioms sparse_bounded_alphabet
#print axioms sparse_small_primes
end Cyclic.Orders.NearFour
end
