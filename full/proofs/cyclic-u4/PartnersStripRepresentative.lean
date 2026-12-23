import PartnersStripCarry

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {p j m : ℕ} {X Y : H p j → ℚ}


variable [NeZero p]

/-- The explicit representatives use integral frequencies divided by p.
The frequencies need not be small, even though the chosen lifts are. -/
lemma Char.frequencies (hx : Char m X) :
    ∃ a : Fin j → ℤ, ∀ z : J p j,
      X₀ X z = (∑ i, (a i : ℚ) * (z i).val) / p := by
  have h (i : Fin j) := hx.times (Pi.single i 1)
  unfold Whole at h
  choose a ha using h
  refine ⟨a,fun z => ?_⟩
  rw [eq_div_iff (by exact_mod_cast NeZero.ne p : (p:ℚ) ≠ 0),X₀,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← ha,nsmul_eq_mul]
  ring

theorem Z_eq_linear (hx : Char m X) (hy : Char m Y) (z : J p j) :
    Z X Y z = Int.fract (X₀ Y z * (X (ρ p j z) - X₀ X z)) := by
  rw [Z,Int.fract_eq_fract,← sub_mul]
  exact (hy.represent z).mul (hx.represent z)

#print axioms Char.frequencies
#print axioms Z_eq_linear

end Cyclic.Partners.Strip
end
