import OrdersCrossingPowerContinuity

/-! Compare both endpoints of each public vertex at the
exact inverse harmonic. This controls all choices of entries
at once and costs only the number of vertices times twice
the harmonic. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
open Cyclic.Orders.Flag.Removal (masked)
variable {I : Type} {j : ℕ} {δ : ℝ}


def AtVertices (V : I → X p r → ZMod p → ℂ) (j : ℕ) (b : ZMod p) (c : X p r)
    (δ : ℝ) (x y : X p (r+1)) :=
  ∀ (w : Word r) (i : I),
    ‖V i (masked c (Fin.tail x) w) ((j:ZMod p)⁻¹*(b+x 0)) -
      V i (masked c (Fin.tail y) w) ((j:ZMod p)⁻¹*(b+y 0))‖ ≤ δ ∧
    ‖V i (masked c (Fin.tail x) w) ((j:ZMod p)⁻¹*b) -
      V i (masked c (Fin.tail y) w) ((j:ZMod p)⁻¹*b)‖ ≤ δ

theorem corner_change {V : I → X p r → ZMod p → ℂ} (hv : ∀ i v, Bdd (V i v))
    {b : ZMod p} {c : X p r} {x y : X p (r+1)} (he : AtVertices V j b c δ x y)
    (a : Word r → I) :
    ‖cornerList V j b c a x - cornerList V j b c a y‖ ≤ (2:ℝ)^r * (j*δ+j*δ) := by
  let F := fun (z : X p (r+1)) (w : Word r) => twist (r-w.card)
    (paired (powered j (V (a w) (masked c (Fin.tail z) w))) (b+z 0) b)
  have hu (z) : Bdd (F z) := by
    intro w
    unfold F
    rw [norm_twist]
    exact powered_pair_bound (hv _ _) _ _ _
  have hs (w) : ‖F x w - F y w‖ ≤ j*δ+j*δ := by
    unfold F
    rw [twist_change]
    exact powered_pair_change (hv _ _) (hv _ _) (he w (a w)).1 (he w (a w)).2
  rw [cornerList,cornerList,← map_sub,Complex.norm_conj]
  refine (Flag.Blur.prod_lip univ (hu x) (hu y) hs).trans_eq ?_
  rw [card_univ,show Fintype.card (Word r) = 2^r by
    simp only [Word,Fintype.card_finset,Fintype.card_fin],Nat.cast_pow,Nat.cast_ofNat]

#print axioms corner_change

end Cyclic.Orders.Joint.Crossing
end
