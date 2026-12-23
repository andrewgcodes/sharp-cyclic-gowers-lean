import OrdersBracketRecorded
import OrdersUnitsProduct

/-! Joint rank is subadditive under simultaneous maps. In particular
it does not increase on rational Lie subalgebras and quotients, and
it is subadditive on arbitrary finite direct products. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

theorem JointCost.subalgebra (h : G.JointCost ⊥ B) (f : VecQ e →ₗ[ℚ] VecQ d)
    (hf : ∀ x y, f (H.bracketQ x y) = G.bracketQ (f x) (f y))
    (hi : Function.Injective f) : H.JointCost ⊥ B := by
  have hk : (⊥ : Submodule ℚ (VecQ d)).comap f = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  rw [← hk]
  exact h.pull f hf

theorem JointCost.quotient (h : G.JointCost ⊥ B) (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (hs : Function.Surjective f) : H.JointCost ⊥ B :=
  h.descend f hf hs bot_le

theorem JointCost.iInf {ι : Type} [Fintype ι] (V : ι → Submodule ℚ (VecQ d))
    (C : ι → ℕ) (h : ∀ i, G.JointCost (V i) (C i)) :
    G.JointCost (⨅ i, V i) (∑ i, C i) := by
  suffices ∀ s : Finset ι, G.JointCost (⨅ i ∈ s, V i) (∑ i ∈ s, C i) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
    refine ⟨Empty,inferInstance,isEmptyElim,isEmptyElim,isEmptyElim,by simp,fun xs _ => ?_⟩
    rw [Fintype.sum_empty]
    exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.iInf_insert]
    exact (h i).inf ih

theorem jointCost_product {ι : Type} [Fintype ι] {m : ι → ℕ}
    (J : ∀ i, Model (m i)) (C : ι → ℕ) (h : ∀ i, (J i).JointCost ⊥ (C i)) :
    (Interleaved.model J).JointCost ⊥ (∑ i, C i) := by
  let V := fun i => (⊥ : Submodule ℚ (VecQ (m i))).comap (Interleaved.readQ J i)
  have he : (⨅ i, V i) = ⊥ := by
    refine bot_unique (fun x hx => show x = 0 from Interleaved.ext_readQ J ?_)
    intro i
    rw [map_zero]
    exact (show x ∈ V i from (iInf_le V i) hx)
  rw [← he]
  apply JointCost.iInf
  intro i
  apply (h i).pull (Interleaved.readQ J i)
  intro x y
  have ht := (Interleaved.projection J i).logQ_bracket
    (Interleaved.continuous_projection J i) x y
  rw [Interleaved.projection_logQ] at ht
  exact ht

#print axioms JointCost.subalgebra
#print axioms JointCost.quotient
#print axioms JointCost.iInf
#print axioms jointCost_product
end Cyclic.Orders.Nil.Model
end
