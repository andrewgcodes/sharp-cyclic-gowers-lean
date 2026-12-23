import OrdersPolarSupports

/-! A mixed second difference of a biaffine form
on an affine cube is independent of its base vertex. The
two ordered cross terms have the same sign. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (Freiman Lifts)
variable {V : Type} [AddCommGroup V]
    {a : X p r} {b : Fin (copiesDiag r) → ZMod p} {c : ZMod p}
    {h : X p r} {D : X p r → Prop} {i : Fin r} {Z : ZMod p → V}
open NearFour (BiAffine)
variable {l s : ℕ} {w : Word r} {k : Fin r}


def rect (g : Word r → ℝ) (w : Word r) (i k : Fin r) : ℝ :=
  g (insert i (insert k w)) - g (insert i w) - g (insert k w) + g w

def cross (Q : BiAffine l s) (u : Fin r → Vec l) (v : Fin r → Vec s) (i k : Fin r) :=
  Q.bil (u i) (v k) + Q.bil (u k) (v i)

lemma square_eval (Q : BiAffine l s) (x a b : Vec l) (y c d : Vec s) :
    Q.eval (x+a+b) (y+c+d) - Q.eval (x+a) (y+c) -
      Q.eval (x+b) (y+d) + Q.eval x y = Q.bil a d + Q.bil b c := by
  simp only [BiAffine.eval,map_add,LinearMap.add_apply]
  ring

def aff (x : Vec l) (u : Fin r → Vec l) (w : Word r) := x + ∑ i ∈ w, u i

lemma aff_insert (x : Vec l) (u : Fin r → Vec l) (hi : i ∉ w) :
    aff x u (insert i w) = aff x u w + u i := by
  rw [aff,aff,sum_insert hi]
  abel

lemma mixed_eval (Q : BiAffine l s) (x : Vec l) (y : Vec s)
    (u : Fin r → Vec l) (v : Fin r → Vec s) (hi : i ∉ w) (hk : k ∉ w) (he : i ≠ k) :
    rect (fun W => Q.eval (aff x u W) (aff y v W)) w i k = cross Q u v i k := by
  have hw : i ∉ insert k w := by simp [he,hi]
  simp only [rect,aff_insert _ _ hw,aff_insert _ _ hi,aff_insert _ _ hk]
  rw [sub_right_comm,square_eval,cross,add_comm]

lemma congr_rect (Q : BiAffine l s) (x : Vec l) (y : Vec s)
    (u : Fin r → Vec l) (v : Fin r → Vec s) (g : Word r → ℝ)
    (hg : ∀ W, ∃ z : ℤ, g W - Q.eval (aff x u W) (aff y v W) = z)
    (hi : i ∉ w) (hk : k ∉ w) (he : i ≠ k) :
    ∃ z : ℤ, rect g w i k - cross Q u v i k = z := by
  choose z hz using hg
  refine ⟨z (insert i (insert k w)) - z (insert i w) - z (insert k w) + z w,?_⟩
  rw [← mixed_eval Q x y u v hi hk he]
  simp only [rect,Int.cast_add,Int.cast_sub,← hz]
  ring

#print axioms square_eval
#print axioms mixed_eval
#print axioms congr_rect

end Cyclic.Orders.Joint.Polarize
end
