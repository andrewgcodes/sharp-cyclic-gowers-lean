import OrdersRectExactFourRaw
import OrdersRectExactFourReadout

/-! Halve the probe family and enlarge the opposite visible tuple.
All retained labels use one set of representatives and one projection
onto the span of actual close differences. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

variable {H I : Type} [AddCommGroup H] {s n m : ℕ}

lemma Cut.mono {S B : H → Prop} {Y : H → Vec s} {P : Finset I}
    {f : H → H → I → ℝ} {c : H → I → Functional s}
    (h : Cut n S B Y P f c) (hn : n ≤ m) : Cut m S B Y P f c :=
  ⟨h.free,fun a ha x i => (h.bound a ha x i).trans (pow_le_pow_right₀ (by norm_num) hn),
    fun a ha i hi x y hx hy he => h.correct a ha i hi x y hx hy (he.trans (eps_le hn)),h.same⟩

theorem cuts (hc : RowCover) (hh : Halving) (hs : SlopeExpansion) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], N ≤ p → ∀ {I : Type} [Fintype I] {r s : ℕ}
        {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
        {Q : I → BiAffine r s} {f : ZMod p → ZMod p → I → ℝ}
        (P : Finset I), P.Nonempty → Input A t D Z Y Q f →
        ∃ (T : Finset I) (i₀ : I) (S : ZMod p → Prop) (s' : ℕ)
          (Y' : ZMod p → Vec s') (c : ZMod p → I → Functional s'),
          T ⊆ P ∧ i₀ ∈ T ∧ P.card ≤ 2^(C*t^17)*T.card ∧
          (∀ a, S a → fullRows (2*A*t^8) D a) ∧ eps (C*t^8) ≤ pr S ∧
          Lifts (C*t^8) Y' ∧ Refines Y Y' ∧ Cut (C*t^9) S (R D) Y' T (diff Z Y Q i₀) c := by
  obtain ⟨k,hk,hhalf⟩ := select hc hh A hA
  obtain ⟨j,hj,hsl⟩ := hs k (hA.trans hk)
  let C := k+(4*j+3)
  have hkc : k ≤ C := Nat.le_add_right _ _
  have hjc : j ≤ C := by unfold C; omega
  refine ⟨C,hk.trans hkc,?_⟩
  intro t ht
  obtain ⟨N,hN⟩ := hsl t ht
  refine ⟨N,?_⟩
  intro p _ hp I fin r s D Z Y Q f P hP h
  choose χ hχ using h.right.character
  obtain ⟨S,T,B,g⟩ := hhalf _ ht P hP h χ hχ
  have hT : 0 < T.card := by
    by_contra! h0
    have hh := g.count
    rw [Nat.eq_zero_of_le_zero h0,mul_zero] at hh
    exact (not_lt_of_ge hh) (card_pos.mpr hP)
  obtain ⟨i₀,hi⟩ := card_pos.mp hT
  obtain ⟨d,Y',hl,hy,hr⟩ := hN hp Y χ B
    (h.right.mono (Nat.mul_le_mul_right _ hk)) hχ g.symm g.bound
  have ha : actual (j*t^9) B Y' := by
    intro v hv
    obtain ⟨w,hw,he⟩ := hr v hv
    refine ⟨w,hw,?_⟩
    intro x
    rw [dot_apply]
    exact he x (Y' x) (fun i => ⟨0,by simp⟩)
  have hl' : j*t^8 ≤ j*t^9 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨w,hw⟩ := raw_family (R D) hy (hl.size.trans hl') ha g.mem hi
  have hz : Freiman S Z :=
    fun a b c d h₁ h₂ h₃ h₄ => h.linear a b c d (full_left (g.rows a h₁))
      (full_left (g.rows b h₂)) (full_left (g.rows c h₃)) (full_left (g.rows d h₄))
  have hy' (x) : ‖Y' x‖ ≤ (2:ℝ)^(j*t^9) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => (Real.norm_eq_abs _).le.trans ((hl.mono hl').bound x i))
  obtain ⟨c,hc⟩ := hw.reduce (diff_freiman hz Y Q i₀) (hl.size.trans hl') hy'
  refine ⟨T,i₀,S,_,Y',c,g.sub,hi,g.count.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hkc))),
    g.rows,(eps_le (Nat.mul_le_mul_right _ hkc)).trans g.mass,
    hl.mono (Nat.mul_le_mul_right _ hjc),extends_fst hy,hc.mono ?_⟩
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ (by omega)
  unfold cut C
  rw [add_mul,add_mul,mul_assoc]
  omega

#print axioms cuts
end Cyclic.Orders.NearFour.Exact.Axis
end
