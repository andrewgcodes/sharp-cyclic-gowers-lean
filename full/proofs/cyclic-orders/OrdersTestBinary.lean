import OrdersTestPrevious

/-! For simultaneous control it suffices to distinguish binary
sums. Look at the last bit where two words differ. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]

def bit (x : Z m) (b : Bool) := if b then x else 0
def encoded (z : W → Z m) (a : Fin n → Z m) (p : W × (Fin n → Bool)) :=
  z p.1 + ∑ i, bit (a i) (p.2 i)

theorem last_difference (x y : Fin n → Bool) (hne : x ≠ y) :
    ∃ i, x i ≠ y i ∧ ∀ j, i < j → x j = y j := by
  let S := univ.filter (fun i => x i ≠ y i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨S.max' h,(mem_filter.mp (S.max'_mem h)).2,
    fun j hj => Classical.byContradiction fun he => hj.not_ge (le_max' S j (mem_filter.mpr ⟨mem_univ j,he⟩))⟩

end Cyclic.Orders.Joint.Test
end
