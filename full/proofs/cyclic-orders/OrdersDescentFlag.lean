import OrdersDescentFlagShift

/-! The projected tuple is deterministic and simultaneously regular
on the whole group. Its dimension and all bit costs are independent
of the passive dimension and of the two reconstruction matrices. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
set_option autoImplicit false

theorem projected {n M u q p m d : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m} {W : ℝ}
    (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) (P : Projection γ χ u q ((2:ℝ)^n) W M)
    (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) :
    Nonempty (Projected (20*n) M γ χ Z W) := by
  obtain ⟨ν,hν⟩ := Recover.frequencies (Recover.affine P hc)
  have hcard : 2^(n+2*(u+q+q)) ≤ 2^(20*n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨{
    k := Fast.dim m u q
    freq := ν
    lift := Recover.tuple P Z
    lifts := ?_
    char := hν
    corr := Recover.corr P Z
    integer := Recover.integer P hz hc
    card := (Recover.corr_card P hz hc).trans hcard
    bound := Recover.corr_bound P hz hn hu hq
    vis := Recover.visible P
    act := Recover.active P
    edge_vis := Recover.edge_vis P Z
    blocks := Recover.blocks P hz hc
    shift := Recover.shift P hz hc hn hu hq hν
  }⟩
  refine ⟨?_,fun x i => (Nil.abs_coord_le _ i).trans (Recover.tuple_bound P hz hn hu hq x),
    fun i => ⟨ν i,fun x => ?_⟩,?_⟩
  · unfold Fast.dim Fast.size
    have := hz.size
    omega
  · obtain ⟨z,hz'⟩ := hν x i
    exact ⟨z,sub_eq_iff_eq_add'.mp hz'⟩
  intro
  exact (Recover.regular P hz hc).trans hcard

theorem make_projected : MakeProjected := @projected

#print axioms projected
#print axioms make_projected
end Cyclic.Orders.Flag
end
