import OrdersHeightPower

/-! Combine the independent sums with the actual width
bound from the scalar sheet. This is a bound for points
in a subgroup before any covolume comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}
variable {I Y : Type} [Fintype I] [AddCommGroup Y] [Module ℝ Y]
variable {p n s h A m : ℕ}


theorem count_relations {S : Response.Sheet p}
    (hs : Fintype.card I ≤ oppositeWidth S) (hw : width S ≤ m)
    (D : I → Finset α) (hd : ∀ i, (D i).Nonempty)
    {Γ : AddSubgroup V} {π : V →ₗ[ℝ] W} {U : Submodule ℝ W} {R : V →ₗ[ℝ] ℝ}
    (F : I → α → V) (tag : I → α → β) (C : I → β → W) (u : I → α → W)
    (hdense : ∀ i, p ≤ 2^(A*n) * (D i).card)
    (hcost : ∀ i, ((D i).image (tag i)).card ≤ 2^(A*n*oppositeWidth S))
    (hmem : ∀ i, ∀ x ∈ D i, F i x ∈ Γ) (hsize : ∀ i, ∀ x ∈ D i, ‖F i x‖ ≤ L)
    (hread : ∀ i, ∀ x ∈ D i, R (F i x) = 0)
    (hπ : ∀ i, ∀ x ∈ D i, π (F i x) = C i (tag i x) + u i x)
    (hu : ∀ i, ∀ x ∈ D i, u i x ∈ U)
    (clock : W →ₗ[ℝ] Y) {d : I → Y} (hi : LinearIndependent ℝ d) (z : I → α → ℝ)
    (hz : ∀ i, Set.InjOn (z i) (D i : Set α))
    (he : ∀ i, ∀ x ∈ D i, clock (u i x) = z i x • d i) :
    ∃ T : Finset V, p^Fintype.card I ≤ 2^(2*A*n*m) * T.card ∧
      ∀ v ∈ T, v ∈ restricted Γ π U R ∧ ‖v‖ ≤ Fintype.card I * (2*L) := by
  obtain ⟨T,ht,hT⟩ := completion_product D hd F tag C u hmem hsize hread hπ hu clock hi z hz he
  have hp := count_power D tag hdense hcost ht
  have hb := sheet_bits (A:=A) (n:=n) hs hw
  exact ⟨T,hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)),hT⟩

#print axioms count_relations

end Cyclic.Orders.Joint.Height
end
