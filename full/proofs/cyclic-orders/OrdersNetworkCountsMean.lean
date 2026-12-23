import OrdersNetworkCountsReadout

/-! The finite average over all offsets of the average along one line
is the empirical cube average. No condition on the reduction
of the chosen direction modulo the period is needed. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical
set_option autoImplicit false
variable {d k p arity : ℕ} {G : Model d}

namespace Lines
open scoped BigOperators

variable [NeZero p]
abbrev Steps (arity p : ℕ) := Fin arity → ZMod p

def liftParam (z : Param arity (ZMod p)) : Param arity ℤ := (z.1.val,fun j => (z.2 j).val)
def reduce (p : ℕ) (z : Param arity ℤ) : Param arity (ZMod p) := ((z.1:ZMod p),fun j => (z.2 j:ZMod p))

omit [NeZero p] in
lemma reduce_word (a : Param arity ℤ) (w : Vertex arity) :
    (↑(atWord a w) : ZMod p) = atWord (reduce p a) w := by
  simp [atWord,affine,reduce]

lemma reduce_line (z : Param arity (ZMod p)) (v : Param arity ℤ) (n : ZMod p) :
    reduce p (line (liftParam z) v n.val) = z + reduce p ((n.val:ℤ) • v) := by
  apply Prod.ext
  · simp [reduce,line,liftParam]
  · funext j
    simp [reduce,line,liftParam]

variable (g : Cycle G p) (F : G.Readout)

def evaluate (z : Param arity (ZMod p)) : ℂ :=
  Gowers.cube (fun _ : Vertex arity => Regular.pull G g.rep F) z.2 z.1

def along (v : Param arity ℤ) (z : Param arity (ZMod p)) (n : ZMod p) : ℂ :=
  cubeReadout arity F ((cubeModel G arity).project (raw g (liftParam z) v n.val))

lemma along_eq (v : Param arity ℤ) (z : Param arity (ZMod p)) (n : ZMod p) :
    along g F v z n = evaluate g F (z + reduce p ((n.val:ℤ) • v)) := by
  rw [along,cube_read,evaluate,Gowers.cube]
  refine prod_congr rfl fun w _ => ?_
  change Gowers.twist w.card (F (G.project _)) =
    Gowers.twist w.card (F (G.project (g.rep (atWord _ w))))
  apply congrArg (Gowers.twist w.card)
  apply congrArg F
  apply G.project_eq.mpr
  apply g.periodic
  rw [reduce_word,reduce_line,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma shifted (b : Param arity (ZMod p)) :
    (𝔼 h : Steps arity p, 𝔼 x : ZMod p, evaluate g F ((x,h)+b)) =
      Regular.empirical arity (Regular.pull G g.rep F) := by
  unfold Regular.empirical Gowers.mixed
  apply Fintype.expect_equiv (Equiv.addRight b.2)
  intro h
  exact Fintype.expect_equiv (Equiv.addRight b.1) _ _ (fun _ => rfl)

lemma average (v : Param arity ℤ) :
    (𝔼 h : Steps arity p, 𝔼 x : ZMod p, 𝔼 n : ZMod p, along g F v (x,h) n) =
      Regular.empirical arity (Regular.pull G g.rep F) := by
  have he (h : Steps arity p) : (𝔼 x : ZMod p, 𝔼 n : ZMod p, along g F v (x,h) n) =
      𝔼 n : ZMod p, 𝔼 x : ZMod p, along g F v (x,h) n :=
    expect_comm _ _ (fun x n => along g F v (x,h) n)
  simp_rw [he]
  rw [expect_comm]
  simp_rw [along_eq,shifted,Fintype.expect_const]

lemma mean_close {X : Type} [Fintype X] [Nonempty X] {f : X → ℂ}
    {z : ℂ} {ε : ℝ} (h : ∀ x, ‖f x - z‖ ≤ ε) : ‖(𝔼 x, f x) - z‖ ≤ ε := by
  have he : (𝔼 x, (f x - z)) = (𝔼 x, f x) - z := by rw [expect_sub_distrib,Fintype.expect_const]
  rw [← he]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty (fun x _ => h x))

#print axioms average
end Lines
end Cyclic.Orders.Nil.Balance
end
