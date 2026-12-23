import OrdersPolarSquare

/-! The strict angle bound turns equality modulo
one of two mixed differences into equality over the reals. -/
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


lemma rect_bound {g : Word r → ℝ} (hg : ∀ W, |g W| ≤ 1/20000) (w : Word r) (i k : Fin r) :
    |rect g w i k| ≤ 2/10000 := by
  have h₁ := abs_le.mp (hg (insert i (insert k w)))
  have h₂ := abs_le.mp (hg (insert i w))
  have h₃ := abs_le.mp (hg (insert k w))
  have h₄ := abs_le.mp (hg w)
  rw [rect,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma small_unique {x y z : ℝ} (hx : |x| ≤ 2/10000) (hy : |y| ≤ 2/10000)
    (ha : ∃ a : ℤ, x-z = a) (hb : ∃ b : ℤ, y-z = b) : x = y := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hs : |((a-b:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,← ha,← hb,sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans_lt (by linarith only [hx,hy])
  have ht : |a-b| < (1:ℤ) := by exact_mod_cast hs
  have he : a = b := by rw [abs_lt] at ht;omega
  rw [he] at ha
  linarith only [ha,hb]

theorem rect_fixed (Q : BiAffine l s) (x : Vec l) (y : Vec s)
    (u : Fin r → Vec l) (v : Fin r → Vec s) (g : Word r → ℝ)
    (hg : ∀ W, ∃ z : ℤ, g W - Q.eval (aff x u W) (aff y v W) = z)
    (hb : ∀ W, |g W| ≤ 1/20000)
    (hi : i ∉ w) (hk : k ∉ w) (he : i ≠ k) :
    rect g w i k = rect g ∅ i k :=
  small_unique (rect_bound hb _ _ _) (rect_bound hb _ _ _)
    (congr_rect Q x y u v g hg hi hk he)
    (congr_rect Q x y u v g hg (notMem_empty _) (notMem_empty _) he)

#print axioms rect_bound
#print axioms small_unique
#print axioms rect_fixed

end Cyclic.Orders.Joint.Polarize
end
