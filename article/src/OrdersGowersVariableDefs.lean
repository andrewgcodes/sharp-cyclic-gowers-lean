import OrdersVariableDefs

/-! The input bit scale and allowable exceptional density are separate.
The constant bounding losses is chosen before both. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def ForwardOne (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ g : Domain p a b → ℝ, VertexExpansion k j L η g →
      ∃ T, Choice j (L^C) T ∧
        MixedExpansion k j (L^C) (C*η) (fun x => g x - T x x)

def Terminal (k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
    ∀ g : Domain p a b → ℝ, VertexExpansion k 0 L η g →
      ∃ f, NP (k-1) (L^C) f ∧ ∃ m : Domain p a b → ℝ, (Cube.values m).card ≤ 2^(L^C) ∧
        Cube.pr (fun x => g x ≠ f x + m x) ≤ C*η

variable {k j L M : ℕ} {H : Type} [AddCommGroup H]

theorem Choice.mono {T : H → H → ℝ} (h : Choice j L T) (hl : L ≤ M) :
    Choice j M T := by
  obtain ⟨S,hs,hf,ht⟩ := h
  exact ⟨S,hs.trans (Nat.pow_le_pow_right (by decide) hl),
    fun f h => (hf f h).mono hl,ht⟩

theorem MixedExpansion.mono [Fintype H] {g : H → ℝ} {η ε : ℝ}
    (h : MixedExpansion k j L η g) (hl : L ≤ M) (he : η ≤ ε) :
    MixedExpansion k j M ε g := by
  obtain ⟨d,hd,P,hp,S,hs,hf,hg⟩ := h
  refine ⟨d,hd.trans hl,P,fun i => (hp i).mono hl,S,
    hs.trans (Nat.pow_le_pow_right (by decide) hl),fun f h => (hf f h).mono hl,
    le_trans (Cube.pr_mono ?_) (hg.trans he)⟩
  rintro c h ⟨z,f,hz,hf',hx⟩
  exact h ⟨z,f,fun w i => (hz w i).trans (pow_le_pow_right₀ (by norm_num) hl),hf',hx⟩

end Cyclic.Orders.Agreement
end
