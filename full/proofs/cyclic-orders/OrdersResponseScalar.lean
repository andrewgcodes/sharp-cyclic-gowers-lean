import OrdersResponseCapacity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-! A finite collection of values in a real vector space can be
encoded in one scalar, with an additive left inverse on the
generated group. This also keeps arbitrary integral words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Denom.Exact
variable {X V : Type} [Fintype X] [AddCommGroup V] [Module ℝ V]

theorem scalarize (q : X → V) :
    ∃ (a : V →+ ℝ) (b : ℝ →+ V), ∀ x, b (a (q x)) = q x := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  let W := Submodule.span ℚ (Set.range q)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hw : Module.rank ℚ W < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact (Module.rank_lt_aleph0 ℚ W).trans Cardinal.aleph0_lt_continuum
  obtain ⟨u,hu⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hw
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  obtain ⟨r,hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  refine ⟨(u.comp r).toAddMonoidHom,(W.subtype.comp v).toAddMonoidHom,?_⟩
  intro x
  let y : W := ⟨q x,Submodule.subset_span (Set.mem_range_self _)⟩
  change W.subtype ((v.comp u) ((r.comp W.subtype) y)) = W.subtype y
  rw [hr,hv]
  rfl

omit [Module ℝ V] in
lemma words {G : Type} [AddCommGroup G] (a : V →+ G) {n d : ℕ} {P : Fin d → V}
    {x : V} (h : IBox n P x) : IBox n (a ∘ P) (a x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,by simp [ev,map_sum]⟩

omit [Module ℝ V] in
lemma restore (a : V →+ ℝ) (b : ℝ →+ V) {d n : ℕ} {P : Fin d → V}
    (h : ∀ i, b (a (P i)) = P i) {x : V} (hx : IBox n P x) : b (a x) = x := by
  obtain ⟨z,_,rfl⟩ := hx
  simp only [ev,map_sum,map_zsmul,h]

theorem vector_capacity (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d e : ℕ},
      d ≤ A*(t^b)^3 → e ≤ A*(t^b)^3 →
      ∀ (P : I → Fin d → V) (W : Fin e → V),
      ∃ (k : ℕ) (Y : Fin k → V), k ≤ C*(1+e+d*t) ∧
        99/100 ≤ Cube.pr (fun j : Fin (draws b) → I => ∀ v,
          (∀ i, ∃ x y, IBox (A*t^b) (P (j i)) x ∧ IBox (A*t^b) W y ∧ x+y=v) →
          IBox (t^b) Y v) := by
  obtain ⟨C,N,hC,H⟩ := capacity b hb A ha
  refine ⟨C,N,hC,?_⟩
  intro t ht htN I _ _ d e hd he P W
  obtain ⟨u,v,hv⟩ := scalarize (Sum.elim (fun z : I × Fin d => P z.1 z.2) W)
  obtain ⟨k,Y,hk,hY⟩ := H t ht htN hd he (fun j => u ∘ P j) (u ∘ W)
  refine ⟨k,v ∘ Y,hk,hY.trans (Cube.pr_mono ?_)⟩
  intro j hj z hz
  have hu (i) : ∃ x y, IBox (A*t^b) (u ∘ P (j i)) x ∧ IBox (A*t^b) (u ∘ W) y ∧ x+y=u z := by
    obtain ⟨x,y,hx,hy,rfl⟩ := hz i
    exact ⟨_,_,words u hx,words u hy,(map_add u x y).symm⟩
  have h := words v (hj (u z) hu)
  let i₀ : Fin (draws b) := ⟨0,by unfold draws;omega⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := hz i₀
  rw [map_add,map_add,restore u v (fun l => hv (.inl (j i₀,l))) hx,
    restore u v (fun l => hv (.inr l)) hy] at h
  exact h

#print axioms scalarize
#print axioms vector_capacity
end Cyclic.Orders.Joint.Response
end
