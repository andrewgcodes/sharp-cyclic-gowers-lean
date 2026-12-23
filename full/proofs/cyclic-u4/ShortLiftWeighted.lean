import ShortLiftQuotient

/-! The projected defect is an exact integral cocycle. Its average is a
bounded rational primitive. The final denominator divides the exponent
of the group, independently of the averaging denominator. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Cyclic.Short.Lift
open Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {d Q p e n M : ℕ}

def primitive (w : H → H → Fin d → ℤ) (a : H) (i : Fin d) : ℚ :=
  (∑ c, (w a c i : ℚ)) / Fintype.card H

theorem primitive_defect (w : H → H → Fin d → ℤ)
    (hc : ∀ a b c, w a b + w (a+b) c = w a (b+c) + w b c) (a b : H) (i : Fin d) :
    defect (primitive w) a b i = (w a b i : ℚ) := by
  have he (c : H) : (w a b i : ℚ) + w (a+b) c i = w a (b+c) i + (w b c i : ℚ) := by
    exact_mod_cast congrFun (hc a b c) i
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun c _ => he c)
  have hshift : (∑ c, (w a (b+c) i : ℚ)) = ∑ c, (w a c i : ℚ) :=
    Equiv.sum_comp (Equiv.addLeft b) (fun y => (w a y i : ℚ))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hshift] at hs
  have hp : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [defect, Pi.sub_apply, Pi.add_apply, primitive, ← add_div, ← sub_div]
  rw [div_eq_iff hp]
  linarith only [hs]

theorem primitive_le (w : H → H → Fin d → ℤ)
    (h : ∀ a b i, (w a b i).natAbs ≤ M) (a : H) (i : Fin d) :
    |primitive w a i| ≤ (M:ℚ) := by
  have hp : 0 < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [primitive,abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (b : H) : |(w a b i : ℚ)| ≤ M := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (h _ _ _)
  refine (Finset.sum_le_sum (s := univ) (fun b _ => hh b)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem proj_coeff_bound {m : ℕ} (hm : 2 ≤ m) (hd : d ≤ m) :
    d * (bound d 4 * 1) ≤ 2^(m^6) := by
  have h4 : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [mul_one]
  refine (Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le) (bound_le hm hd h4)).trans ?_
  rw [← pow_add,pow_succ m 5]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h5 : m ≤ m^5 := Nat.le_self_pow (by decide) _
  exact (Nat.add_le_add_right h5 _).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hm)

set_option exponentiation.threshold 5000000 in
theorem error_bound (hn : 2 ≤ n) (hd : d ≤ Q) (hq : Q ≤ n^700000) :
    32*Q + d*(4*(32*Q)) ≤ n^1500000 := by
  have hQ : Q ≤ n^700000 := hq
  have h4 : 160 ≤ n^100000 := (by decide : 160 ≤ 2^8).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) (by decide)))
  have h : 32*Q + d*(4*(32*Q)) ≤ 160 * ((n^700000)^2) := by
    have hc := Nat.mul_le_mul (hd.trans hQ) hQ
    have hle : n^700000 ≤ (n^700000)^2 := Nat.le_self_pow (by decide) _
    rw [sq] at hle ⊢
    linarith only [hQ,hc,hle]
  refine h.trans ((Nat.mul_le_mul_right _ h4).trans_eq ?_)
  rw [← pow_mul,← pow_add]

set_option exponentiation.threshold 5000000 in
theorem weighted_lifts_of (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (B : Balls V) (hB : Stable B) (F : H → V)
    (hF : covered B (fun _ => True) F ((2:ℝ)^n)) (s : ℤ) (hm : 4200000 ≤ M) :
    ∃ (g : H → V), Correction n F g ∧ ∃ d ≤ n^700000,
      ∃ (P : Fin d → V) (ω : H → H → Fin d → ℤ) (ψ : H → Fin d → ℚ),
        (∀ i, Differences F 9 (P i)) ∧ (∀ a b i, (ω a b i).natAbs ≤ 2^(n^M)) ∧
        (∀ a b, B.near (n^1500000) (s • defect g a b - ∑ i, ω a b i • P i)) ∧
        (∀ a b c, ω a b + ω (a+b) c = ω a (b+c) + ω b c) ∧
        (∀ a b i, defect ψ a b i = (ω a b i : ℚ)) ∧ (∀ a i, |ψ a i| ≤ (2:ℚ)^(n^M)) ∧
        (∀ a i, ∃ m : ℤ, (p^e : ℕ) • ψ a i = (m : ℚ)) ∧
        (∀ a b u v, defect g a b = defect g u v → ω a b = ω u v) := by
  obtain ⟨g,hg,d,Q,U,c,hd,hQ,hU,hc,he⟩ := compression hn hp hlarge hann B hB F hF s
  let w := fun a b => c (defect g a b)
  obtain ⟨piv⟩ := exists_pivot (discrepancy w) (discrepancy_le w (fun _ _ => hc _))
  let ω := fun a b => piv.proj *ᵥ w a b
  have hω : ∀ a b i, (ω a b i).natAbs ≤ 2^(n^M) := by
    intro a b i
    have hlow : n ≤ n^700000 := Nat.le_self_pow (by decide) _
    refine (piv.proj_vec_le _ (hc (defect g a b)) i).trans
      ((proj_coeff_bound (hn.trans hlow) (hd.trans hQ)).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) hm)
  have hcoc := projected_cocycle w piv
  have hψ := primitive_defect ω hcoc
  refine ⟨g,hg,d,hd.trans hQ,fun i => (piv.D : ℚ)⁻¹ • U i,ω,primitive ω,
    fun i => (hU i).scale _,hω,?_,hcoc,hψ,?_,?_,?_⟩
  · exact fun a b => B.mono (error_bound hn hd hQ) (project_error B hB g s U w piv he a b)
  · intro a i
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using primitive_le ω hω a i
  · exact lift_integral hann _ (fun a b i => ⟨_,hψ a b i⟩)
  · intro a b u v h
    simp only [ω,w,h]

/-- Generic construction, with no height assumption on the outputs
or their ambient rational vector space. Set s to 1 or -1. -/
theorem weighted_lifts (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (B : Balls V) (hB : Stable B) (F : H → V)
    (hF : covered B (fun _ => True) F ((2:ℝ)^n)) (s : ℤ) :
    ∃ (g : H → V), Correction n F g ∧ ∃ d ≤ n^700000,
      ∃ (P : Fin d → V) (ω : H → H → Fin d → ℤ) (ψ : H → Fin d → ℚ),
        (∀ i, Differences F 9 (P i)) ∧ (∀ a b i, (ω a b i).natAbs ≤ 2^(n^5000000)) ∧
        (∀ a b, B.near (n^1500000) (s • defect g a b - ∑ i, ω a b i • P i)) ∧
        (∀ a b c, ω a b + ω (a+b) c = ω a (b+c) + ω b c) ∧
        (∀ a b i, defect ψ a b i = (ω a b i : ℚ)) ∧ (∀ a i, |ψ a i| ≤ (2:ℚ)^(n^5000000)) ∧
        (∀ a i, ∃ m : ℤ, (p^e : ℕ) • ψ a i = (m : ℚ)) ∧
        (∀ a b u v, defect g a b = defect g u v → ω a b = ω u v) :=
  weighted_lifts_of hn hp hlarge hann B hB F hF s (by decide)

#print axioms primitive_defect
#print axioms primitive_le
#print axioms weighted_lifts

end Cyclic.Short.Lift
end
