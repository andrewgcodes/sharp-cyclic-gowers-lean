import OrdersBracketRead
import OrdersBracketRecorded

/-! Sharp realization by bounded blocks. Every factor is a weighted
unitriangular group on a strictly increasing list of row weights. The
rational map on the generated subalgebra is onto every filtered layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

open Blocks Tensor

theorem JointCost.filtered_blocks (h : G.JointCost ⊥ B) (hk : 1 ≤ G.step) :
    ∃ (n : ℕ) (f : Fin n → Shape G.step), 1 ≤ n ∧ n ≤ 2^G.step * B + 1 ∧
      ∃ P : Units.Presentation (ambient f) G,
        ∀ i, (P.S ⊓ (ambient f).layerQ i).map P.q = G.layerQ i := by
  let p : Submodule ℚ (VecQ d) := ⊥
  let L := p.liftQ (LinearMap.id : VecQ d →ₗ[ℚ] VecQ d) bot_le
  have hc : Cost 1 (fun xs => G.rightWord xs) B :=
    Cost.post h L le_rfl (by intros; rfl)
  obtain ⟨ι,ii,r,l,v,hi,he⟩ := hc
  let J := Option (ι × Shape G.step)
  let n := Fintype.card J
  let e : J ≃ Fin n := Fintype.equivFin J
  let f : Fin n → Shape G.step := fun j =>
    Option.elim (e.symm j) (Shape.first hk) Prod.snd
  let u : Fin n → Factors d := fun j =>
    Option.elim (e.symm j) 0 (fun a => l a.1)
  let key := fun i s => e (some (i,s))
  have hcard : n = Fintype.card ι * Fintype.card (Shape G.step) + 1 := by
    rw [show n = Fintype.card (Option (ι × Shape G.step)) from rfl,
      Fintype.card_option,Fintype.card_prod]
  refine ⟨n,f,by omega,?_,present f u G rfl r v key l ?_ ?_ he⟩
  · rw [hcard,Nat.mul_comm _ (Fintype.card (Shape _))]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Shape.card_le _) hi) _
  · intro i s; simp [key,f,Option.elim]
  · intro i s; simp [key,u,Option.elim]

theorem JointCost.sharp_presentation (h : G.JointCost ⊥ B) (hk : 1 ≤ G.step) :
    Units.Blocks G (2^G.step * B + 1) := by
  obtain ⟨n,f,hn,hf,P,_⟩ := h.filtered_blocks hk
  refine ⟨n,fun i => Tri.dim (f i).row,family f,hn,hf,fun i => ⟨rfl,?_⟩,⟨P⟩⟩
  refine (Tri.dim_le (f i).row).trans ?_
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (f i).len_le _) _

theorem JointCost.presentation (h : G.JointCost ⊥ B) (hk : 1 ≤ G.step) :
    Units.Blocks G ((G.step+1)^G.step * (B+1)) := by
  obtain ⟨n,ds,J,hn,hf,hh,hs⟩ := h.sharp_presentation hk
  refine ⟨n,ds,J,hn,hf.trans ?_,hh,hs⟩
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.one_le_pow _ _ (by omega))

#print axioms JointCost.filtered_blocks
#print axioms JointCost.sharp_presentation
#print axioms JointCost.presentation
end Cyclic.Orders.Nil.Model
end
