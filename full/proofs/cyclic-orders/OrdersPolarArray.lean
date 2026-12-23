import OrdersPolarComponents

/-! Every coordinate of the actual expanded array
belongs to any linear space containing the ordinary and
three nonordinary types of observation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
open NearFour.Exact.KernelGrid (cast)
variable (W : Submodule ℝ (Point (ZMod p) → ℝ))


variable {G Z W}

lemma Contains.new (hw : Contains G Z W) (hz : extendsAll G Z)
    (i : Fin 3) (j : Fin G.S.d) (a : Fin (G.S.newWidth i)) :
    (fun x => G.S.X (entry i x) j * (G.H i).value (companion i x) a) ∈ W := by
  let H := G.H i
  have h₁ := hw.visible (new_plain G Z hz i j a)
  have h₂ := product_member G W i j H.C.θ H.b a (hw.angles i j)
  have h₃ := product_member G W i j (fun x y => cast H.C.q (H.C.w x y)) H.b a (hw.floors i j)
  have h₄ := product_member G W i j (fun x y => cast H.C.k (H.C.z x y)) H.c a (hw.words i j)
  simp only [Response.Opposite.Expansion.value,Pi.add_apply,mul_add]
  exact W.add_mem (W.add_mem (W.add_mem h₁ h₂) h₃) h₄

lemma Contains.array (hw : Contains G Z W) (hz : extendsAll G Z) (j : Fin G.S.width) :
    (fun x => G.S.expanded G.H x j) ∈ W := by
  obtain ⟨k,rfl⟩ := (Fintype.equivFin G.S.Positions).surjective j
  rcases k with ⟨i,u,v⟩ | ⟨i,u,v⟩
  · simpa only [Sheet.expanded,Sheet.stack,Equiv.symm_apply_apply,Pi.smul_apply,
      smul_eq_mul] using hw.visible (old_plain G Z hz i u v)
  · simpa only [Sheet.expanded,Sheet.stack,Equiv.symm_apply_apply,Pi.smul_apply,
      smul_eq_mul] using hw.new hz i u v

theorem Contains.read (hw : Contains G Z W) (hz : extendsAll G Z)
    (M : Vec G.S.width →ₗ[ℝ] ℝ) : (fun x => M (G.S.expanded G.H x)) ∈ W :=
  linear_member W _ M (hw.array hz)

#print axioms Contains.new
#print axioms Contains.array
#print axioms Contains.read

end Cyclic.Orders.Joint.Polarize
end
