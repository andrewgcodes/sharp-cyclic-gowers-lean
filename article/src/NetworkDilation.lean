import NetworkDilationGrowth

/-! # Finite third-difference alphabet (Section 10)

The argument works for every finite abelian group annihilated by p^e.
The threshold depends only on the bit bound. The sole earlier proposition
taken as an argument is the common-row bound used by Section 8. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

/-- A rational-linear combination of lifts, with an arbitrary target. -/
theorem alphabet_general (rows : Denom.Exact.Rows) :
    ∃ (C : ℕ) (threshold : ℕ → ℕ),
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      {n p e : ℕ}, 2 ≤ n → Nat.Prime p → threshold n < p →
      (∀ x : H, p^e • x = 0) → ∀ q : H → V, len (values (Cube.delta q)) ≤ (2:ℝ)^n →
      ∃ d ≤ n^C, ∃ (z : H → Fin d → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] V) (t : H → V),
        (∀ x i, |z x i| ≤ (2:ℚ)^(n^C)) ∧ (∀ b i, ∃ a : ℤ, Cube.delta z b i = (a:ℚ)) ∧
        len (values t) ≤ (2:ℝ)^(n^C) ∧ ∀ x, q x = A (z x) + t x := by
  obtain ⟨c,hex⟩ := exact_dilation rows
  obtain ⟨C,hC⟩ := uniform_bounds c
  refine ⟨C,limit c,?_⟩
  intro H V _ _ _ _ n p e hn hp hlarge hann q hq
  obtain ⟨z,A,t,hz,hi,ht,he⟩ := finish hex hn hp hann hlarge q (cnt_pow.mpr hq)
  obtain ⟨hr,hb,hv⟩ := hC n hn
  refine ⟨_,hr,z,A,t,?_,hi,cnt_pow.mp (ht.trans hv),he⟩
  intro x i
  exact (hz x i).trans (by exact_mod_cast hb)

/-- Proposition 10.3 with the real target of the manuscript. -/
theorem alphabet (rows : Denom.Exact.Rows) :
    ∃ (C : ℕ) (threshold : ℕ → ℕ),
    ∀ {G : Type} [AddCommGroup G] [Fintype G] {n p e : ℕ}, 2 ≤ n → Nat.Prime p →
      threshold n < p → (∀ x : G, p^e • x = 0) → ∀ q : G → ℝ,
      len (values (Cube.delta q)) ≤ (2:ℝ)^n →
      ∃ d ≤ n^C, ∃ (z : G → Fin d → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] ℝ) (t : G → ℝ),
        (∀ x i, |z x i| ≤ (2:ℚ)^(n^C)) ∧ (∀ b i, ∃ a : ℤ, Cube.delta z b i = (a:ℚ)) ∧
        len (values t) ≤ (2:ℝ)^(n^C) ∧ ∀ x, q x = A (z x) + t x := by
  obtain ⟨C,threshold,h⟩ := alphabet_general rows
  exact ⟨C,threshold,fun hn hp ht hann q hq => h hn hp ht hann q hq⟩

#print axioms alphabet_general
#print axioms alphabet

end Cyclic.Network.Dilation
end
