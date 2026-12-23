import OrdersQuantDefs
import OrdersBinForm
import OrdersPeel

/-! Selected lifts and the real sparse induction. A bit budget
bounds the dimension directly, and bounds the coordinate constants
and the actual lifts exponentially. It places no bound on the real
coefficients of the final polynomial. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H]

abbrev Domain (p a b : ℕ) := Fin b → ZMod (p^a)

def NP (e L : ℕ) (f : H → ℝ) : Prop :=
  ∃ d ≤ L, ∃ G : Model d, G.step = e ∧ G.ChartBound ((2:ℝ)^L) ∧
    ∃ g : H → Vec d, G.Polynomial g ∧ (∀ x, ‖g x‖ ≤ (2:ℝ)^L) ∧
      ∃ F : Vec d → ℝ, Bin.Form G e F ∧ ∀ x, f x = F (g x)

theorem NP.mono {e L M : ℕ} {f : H → ℝ} (h : NP e L f) (hl : L ≤ M) : NP e M f := by
  obtain ⟨d,hd,G,hg,hc,g,hp,hb,hF⟩ := h
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
  exact ⟨d,hd.trans hl,G,hg,hc.mono ht,g,hp,fun x => (hb x).trans ht,hF⟩

def SparseReal (k a b : ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
    eps n ≤ Cube.pr (exactCube (d := k) A q) →
    ∃ (B : Domain p a b → Prop) (f : Domain p a b → ℝ), (∀ x, B x → A x) ∧
      eps (c*n) ≤ Cube.pr B ∧ NP (k-1) (n^c) f ∧ ∀ x, B x → q x = f x

end Cyclic.Orders.Agreement
end
