import OrdersNetworkReverseRead

/-! Use the integer-height theorem at the projected arity k-j. The
fresh cost ceiling can be enlarged before reading the diagonal. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}
namespace Recovery
variable {A S : H → Prop} {q : H → ℝ}

variable [Fintype H] {c u : ℕ} {T : H → H → ℝ} {N : H → ℝ}

def Capturable (k j L u n : ℕ) (A : H → Prop) (T : H → H → ℝ) : Prop :=
  (j = 0 → ∃ d ≤ L, ∃ P : Fin d → ℝ, eps n ≤
    Cube.pr (event (k:=k) A (fun x => T x x) (IBox (L+k) P))) ∧
  (1 ≤ j → ∃ d ≤ L, ∃ F : Fin d → H → ℝ, (∀ i, NP j L (F i)) ∧
    eps (n+1) ≤ Cube.pr (event (k:=k-j) A T
      (Thick (npBalls H (j-1) (L^u)) (L^u) (IBox (L^u) F))))

theorem capture_event (hk : j+2 ≤ k) (hc : 1 ≤ c) (hi : IntegralAt (k-j) c)
    (hn : 2 ≤ n) (hnL : n ≤ L) (hnM : n+1 ≤ M) (hLM : L+k ≤ M) (hu : L^u ≤ M)
    (hN : NP (k-1) L N) (hT : Choice j L T) (he : ∀ x, A x → q x = N x + T x x)
    (hit : Capturable k j L u n A T) :
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (c*(n+1)) ≤ Cube.pr S ∧
      Reduced k j ((M^(c+1))^4) S q := by
  have h₁ : L ≤ M := by omega
  have h₂ : M ≤ M^(c+1) := Nat.le_self_pow (by omega) _
  have h₃ : M^c ≤ M^(c+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hh : 2 ≤ M^(c+1) := by omega
  by_cases hj : j = 0
  · subst j
    obtain ⟨d,hd,P,hp⟩ := hit.1 rfl
    rw [Nat.sub_zero] at hi
    let B := Short.Individual.exactBalls ℝ
    have hm : eps (n+1) ≤ Cube.pr (event (k:=k) A (fun x => T x x) (Thick B 0 (IBox M P))) := by
      apply (eps_le (Nat.le_succ n)).trans (hp.trans (Cube.pr_mono ?_))
      intro x hx
      exact ⟨hx.1,_,hx.2.mono hLM,by rw [sub_self]; exact B.zero _⟩
    have hs := (count_zero A hT).trans (Nat.pow_le_pow_right (by decide) h₁)
    obtain ⟨S,r,b,U,hsub,hdens,hr,_,_,_,hU⟩ :=
      hi (by omega : 2 ≤ n+1) hnM (hd.trans h₁) B Short.Lift.exact_stable
        A (fun x => T x x) P hs hm
    refine ⟨S,hsub,hdens,reduce_zero hk hh (hN.mono (h₁.trans h₂))
      (fun x hx => he _ (hsub x hx)) (P:=fun i => (b:ℚ)⁻¹ • U i) (hr.trans h₃) ?_⟩
    intro x hx
    obtain ⟨y,hy,heq⟩ := hU x hx
    have ht : T x x = y := sub_eq_zero.mp heq
    rw [ht]
    exact hy.mono h₃
  obtain ⟨d,hd,P,hP,hp⟩ := hit.2 (by omega)
  let B := npBalls H (j-1) (L^u)
  have hm : eps (n+1) ≤ Cube.pr (event (k:=k-j) A T (Thick B (L^u) (IBox M P))) :=
    hp.trans (Cube.pr_mono fun _ h => ⟨h.1,h.2.mono le_rfl (fun _ hx => hx.mono hu)⟩)
  have hs := (count A hT).trans (Nat.pow_le_pow_right (by decide) h₁)
  obtain ⟨S,r,b,U,hsub,hdens,hr,_,_,hsrc,hU⟩ :=
    hi (by omega : 2 ≤ n+1) hnM (hd.trans h₁) B (npBalls_stable _ _ _) A T P hs hm
  let P' := fun i => (b:ℚ)⁻¹ • U i
  have hP' (i) : NP j (M^(c+1)) (P' i) := by
    apply NP.qsmul
    apply NP.mono _ (h₁.trans h₂)
    rcases hsrc i with ⟨x,_,hx⟩|⟨l,hl⟩
    · rw [← hx]; exact choice_np hT x
    · rw [← hl]; exact hP l
  refine ⟨S,hsub,hdens,reduce_positive hk (by omega) hh (hN.mono (h₁.trans h₂))
    (choice_increase hT (h₁.trans h₂)) (fun x hx => he x (hsub x hx)) hdens
    (hr.trans h₃) hP' ?_⟩
  intro x hx
  obtain ⟨y,hy,heq⟩ := hU x hx
  refine ⟨y,hy.mono h₃,?_⟩
  apply npBalls_weaken _ (hu.trans h₂)
  exact B.mono (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hu) heq

#print axioms capture_event
end Recovery
end Cyclic.Orders.Agreement
end
