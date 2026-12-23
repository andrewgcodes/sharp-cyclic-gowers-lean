import Partners
import DenomBox

/-! Uniform finite-group cube statements, with the row premise now proved. -/
namespace Cyclic
open Cube Counting

theorem integral_cubes :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n : ℕ) (K : ℝ),
      2 ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ cubeCount A q →
      ∃ d ≤ n^C, ∃ (P : Fin d → V) (S : Finset H), size H/K^C ≤ len S ∧
        ∀ x ∈ S, A x ∧ ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^(n^C)) ∧
          q x = ∑ j, z j • P j :=
  Denom.Exact.exact_cubes Partners.rows

theorem cubes_with_box_error :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n d : ℕ) (K : ℝ) (P : Fin d → V),
      2 ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ num (fun u : Box H => internal A u ∧
        ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^n) ∧ delta q u = ∑ j, z j • P j) →
      ∃ r ≤ n^C, ∃ (W : Fin r → V) (S : Finset H), size H/K^C ≤ len S ∧
        ∀ x ∈ S, A x ∧ ∃ z : Fin r → ℤ, (∀ j, (z j).natAbs ≤ 2^(n^C)) ∧
          q x = ∑ j, z j • W j :=
  Denom.Scalar.box_result Partners.rows

#print axioms integral_cubes
#print axioms cubes_with_box_error
end Cyclic
