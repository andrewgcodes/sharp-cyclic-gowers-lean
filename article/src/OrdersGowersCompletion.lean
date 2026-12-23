import OrdersGowersStep
import OrdersGowersRestriction

/-!
# Completion of sparse exact cubes in every finite abelian group

For d ≥ k the completion cost is a power depending just on k,d. The
stronger power comparison has no lower cutoff on the initial density and
does not use scalar multiplication in the target except by integers.
-/
noncomputable section
namespace Cyclic.Orders
open Finset Sharp Completion
open scoped Classical BigOperators
set_option autoImplicit false

theorem completion_power (k d : ℕ) (hd : k ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
      (A : H → Prop) (q : H → V),
      (Cube.pr (exactCube (d := k) A q))^C ≤ Cube.pr (full (d := d) k A q) := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨1,le_rfl,?_⟩
    intro H V _ _ _ A q
    rw [pow_one]
    exact Cube.pr_mono (fun x h => (full_self A q x).mpr h)
  | succ d hd ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨C * exponent k d, Nat.mul_pos hC (exponent_pos k d),?_⟩
    intro H V _ _ _ A q
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Cube.pr_range _).1 _) (h A q) _).trans (step hd A q)

theorem completion (k d : ℕ) (hk : 1 ≤ k) (hd : k ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (A : H → Prop) (q : H → V),
        eps n ≤ Cube.pr (exactCube (d := k) A q) →
        eps (C*n) ≤ Cube.pr (full (d := d) k A q) := by
  have _ := hk
  obtain ⟨C,hC,h⟩ := completion_power k d hd
  refine ⟨C,hC,?_⟩
  intro n _ H V _ _ _ _ A q hq
  have he : eps (C*n) = eps n ^ C := by
    rw [eps,eps,div_pow,one_pow,Nat.mul_comm C,pow_mul]
  rw [he]
  exact (pow_le_pow_left₀ (by unfold eps; positivity) hq _).trans (h A q)

#print axioms completion_power
#print axioms completion
#print axioms base_to_all
end Cyclic.Orders
end
