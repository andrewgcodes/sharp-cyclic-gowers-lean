import OrdersCoefficientsCompanionDyadic
import OrdersDenomCompanionCost

/-! Theorem 1.2 of the ordered companion: sharp rank with bounded
coefficients. A single set of anchors lies inside the final retained
set. The single denominator bounds apply also when there are no anchors. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

lemma Height.input {k L d : ℕ} {V : Type} [AddCommGroup V]
    {P : Fin d → V} {f : Word k → V} {B : ℝ} (hB : B ≤ (2:ℝ)^L)
    (h : ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧ forwardAlt f = ∑ i, z i • P i) :
    IBox L P (alt f) := by
  apply alt_of_forward (fun _ h => Coefficients.ibox_neg h)
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,fun i => natAbs_le (hz i) hB,he⟩

lemma Height.denominator {L c C D : ℕ} {Q : ℝ} (hq : 1 ≤ Q) (hL : (L:ℝ) ≤ Q)
    (hc : c ≤ C) (hD : 0 < D) (hb : D ≤ 2^(L^c)) : Real.logb 2 D ≤ Q^C := by
  have h : (D:ℝ) ≤ (2:ℝ)^(L^c) := by exact_mod_cast hb
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (Nat.cast_pos.mpr hD) h
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hh
  exact hh.trans (scale_power hq hL hc)

theorem height (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Module ℚ V] (A : H → Prop) (E : Params k H → Prop)
      (q : H → V) (d : ℕ) (K M B : ℝ) (P : Fin d → V),
      2 ≤ K → 1 ≤ M → 1 ≤ B → (∀ c, E c → inside A c) → 1/K ≤ Cube.pr E →
      (symbols A q : ℝ) ≤ M →
      (∀ c, E c → ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ B) ∧
        forwardAlt (fun w => q (slot w c)) = ∑ i, z i • P i) →
      ∃ (S : H → Prop) (r : ℕ) (u : Fin r → H) (D : ℕ),
        (∀ x, S x → A x) ∧ 1/K^C ≤ Cube.pr S ∧
        (r:ℝ) ≤ d+(C:ℝ)*Real.logb 2 (2*K)^(k-1) ∧
        (∀ i, S (u i)) ∧ 1 ≤ D ∧ Real.logb 2 D ≤ (2+d+Real.logb 2 (2*B*M*K))^C ∧
        ∀ x, S x → ∃ z : Fin r → ℤ,
          (∀ i, |(z i:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*B*M*K))^C)) ∧
          q x = ∑ i, z i • ((D:ℚ)⁻¹ • q (u i)) := by
  obtain ⟨c,hc,h⟩ := Height.dyadic k
  let C := 2*c
  have hc' : c ≤ C := by unfold C; omega
  refine ⟨C,hc.trans hc',?_⟩
  intro H V _ _ _ _ A E q d K M B P hk hm hb hi hp hq he
  obtain ⟨n,L,hn,hl,hd,hK,hn',hM,hB,hL,hret⟩ := scale d hk hm hb
  have hs : symbols A q ≤ 2^L := by exact_mod_cast hq.trans hM
  have hpr : eps n ≤ Cube.pr (Coefficients.event (k := k) A q (IBox L P)) :=
    (hK.trans hp).trans (Cube.pr_mono fun x hx =>
      ⟨hi x hx,Height.input hB (he x hx)⟩)
  obtain ⟨S,r,u,D,hS,hden,hr,hu,hD,hbits,hfit⟩ := h hn hl hd A q P hs hpr
  let Q : ℝ := 2+d+Real.logb 2 (2*B*M*K)
  have hQ : 1 ≤ Q := (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)).trans hL
  refine ⟨S,r,u,D,hS,(hret c C le_rfl).trans hden,?_,hu,hD,
    Height.denominator hQ hL hc' hD hbits,?_⟩
  · apply (Nat.cast_le (α := ℝ) |>.mpr hr).trans
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    exact add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr hc')
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _) (by positivity) (Nat.cast_nonneg _))
  intro x hx
  obtain ⟨z,hz,heq⟩ := hfit x hx
  refine ⟨z,fun i => ?_,heq⟩
  rw [int_abs]
  exact height_power hQ hL hc' (hz i)

#check height
#print axioms height
end Cyclic.Orders.Companion
end
