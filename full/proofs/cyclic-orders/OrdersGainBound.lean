import OrdersGainCover

/-! A uniform relative count at costs n⁴ for the centers
and n for the integer coordinates gives absolute rank cubic in n.
Only groups of exponent at most twice two to the power n² occur. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gain
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]


def Tables (C n : ℕ) : Prop :=
  ∀ l ≤ n^2, ∀ d ≤ n^3,
  ∀ (A : Corners.Triple (2*2^l) → Prop) (q : Corners.Triple (2*2^l) → ℝ) (P : Fin d → ℝ),
    eps (n+4) ≤ pr A → Window.Lines A q (IBox n P) →
    ∃ (S : Corners.Triple (2*2^l) → Prop) (D : ℕ) (E : ℝ → Prop), (∀ x, S x → A x) ∧
      eps (C*n) ≤ pr S ∧ 1 ≤ D ∧ (∀ x, S x → E (D • q x)) ∧ Relative n (C*n^4) (C*n) P E

def rank (C n : ℕ) := (2*C+2)*n^3

variable {C : ℕ}

lemma price (hn : 1 ≤ n) (hd : d ≤ n^3) :
    C*n^4 + (C*n+2)*d ≤ n*rank C n := by
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (C*n+2) hd) _).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (n^3)
    (show C*n+2 ≤ C*n+2*n by omega)) _).trans
  unfold rank
  exact le_of_eq (by ring)

theorem counts (h : Tables C n) (hn : 1 ≤ n) (ht : t ≤ n) (hl : l ≤ n^2)
    (hd : d ≤ n^3) (hb : b ≤ n) :
    Counts t l d b (rank C n) n (C*n) := by
  intro A q P hp hR
  have hh : Window.Lines A q (IBox n P) :=
    fun i x y u v hx hy hu hv he hq => (hR i x y u v hx hy hu hv he hq).mono hb
  obtain ⟨S,D,E,hS,hμ,hD,hq,hE⟩ := h l hl d hd A q P
    ((eps_le (by omega : t+4 ≤ n+4)).trans hp) hh
  exact ⟨S,D,E,hS,hμ,hD,hq,grow hE (price hn hd)⟩

#print axioms counts
end Cyclic.Orders.Joint.Gain
end
