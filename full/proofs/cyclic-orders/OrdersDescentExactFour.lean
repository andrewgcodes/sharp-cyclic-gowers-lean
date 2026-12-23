import OrdersDescentExactFourHit

/-! Stable linear states for the cubic primitive. Every output uses
m+u+2q real lifts. Independent labels for the four corners preserve
the unrounded sums and all sufficiently small increments. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Fast
set_option autoImplicit false

theorem charts {n M u q p m r : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {Z : ZMod p → Vec m} {W : ℝ}
    (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) (P : Projection γ χ u q ((2:ℝ)^n) W M)
    (hz : Lifts n Z) (hs : StableGrid n Z) (hc : ∀ x, Congruent γ x (Z x)) :
    Nonempty (Charts (100*n) M γ χ Z (smallActive γ χ W)) := by
  obtain ⟨E,he,hg⟩ := hs
  obtain ⟨f,w,hf,hit⟩ := realize_all P hn hu hq hz he hg
  refine ⟨{
    d := dim m u q
    size := by unfold dim size; have := hz.size; omega
    I := Label Z u q
    finite := inferInstance
    inhabited := inferInstance
    R := output P
    u := f
    w := w
    stable := hf
    base := fun x => read P (point P x (Z x))
    ray := fun s h => read P (point P h (edge Z s h))
    ray_fst := fun _ _ => point_vis _ _ _
    blocks := point_blocks P hz hc
    hit := fun x => hit _ _ (targets P hz hc x 0 0 0 0).1
    hit_one := ?_
    hit_two := ?_
  }⟩
  · intro x s h
    simpa only [map_add] using hit _ _ (targets P hz hc x s h 0 0).2.1
  intro x s h t k
  simpa only [map_add] using hit _ _ (targets P hz hc x s h t k).2.2

#print axioms stable_edge
#print axioms charts
end Cyclic.Orders.NearFour.Exact
end
