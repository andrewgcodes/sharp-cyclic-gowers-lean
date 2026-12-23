import OrdersSeedBlock

/-! All moduli share one pair of width bounds. The small
case is a single character and the large case keeps the
actual translated prime chart with its cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}
variable {N C : ℕ}


def FiniteChart (C n : ℕ) {N : ℕ} [NeZero N] (g : ZMod N → ℂ) : Prop :=
  (N < 16 ∧ ∃ a : ZMod N, g = chi a) ∨ Pulled C n 0 g

lemma small_bits (A C : ℕ) (hn : 2 ≤ n) :
    eps (max (A+2) C*n) ≤ min (eps (A*n)/16) (eps (C*n)) := by
  have he : eps (A*n+4) = eps (A*n)/16 := by
    rw [eps,eps,pow_add,div_div]
    norm_num
  rw [← he]
  refine le_min (eps_le ?_) (eps_le (Nat.mul_le_mul_right n (le_max_right _ _)))
  exact le_trans (by rw [add_mul]; omega : A*n+4 ≤ (A+2)*n)
    (Nat.mul_le_mul_right n (le_max_left _ _))

theorem finite_charts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) [NeZero N],
    ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ U 4 f →
    ∃ g, FiniteChart C n g ∧ Bdd g ∧ eps (max (A+2) C*n) ≤ corr f g := by
  obtain ⟨C,hC,H⟩ := chart_bound A
  refine ⟨C,hC,?_⟩
  intro n hn N _ f hf hu
  obtain ⟨P,hP⟩ := H n hn
  have hs (hN : N < 16) (a : ZMod N) : FiniteChart C n (chi a) :=
    Or.inl ⟨hN,a,rfl⟩
  obtain ⟨g,hg,hb,hc⟩ := Nil.transfer (by decide : 2 ≤ 4) hP (FiniteChart (N:=N) C n) hs
    (fun p hpr _ h8 t q g hG hB => Or.inr ⟨p,hpr,Nat.zero_le _,h8,t,q,g,hG,hB,rfl⟩) hf hu
  exact ⟨g,hg,hb,(small_bits A C hn).trans hc⟩

#print axioms small_bits
#print axioms finite_charts

end Cyclic.Orders.Joint.Seed
end
