import SharpNetworkCountsReadout

/-! The finite average over all offsets of the average along one line
is the empirical four-cube average. No condition on the reduction
of the chosen direction modulo the period is needed. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Coord.Sampling Vertical MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {d k p : ℕ} {G : Model d}

namespace Lines
open scoped BigOperators

variable [NeZero p]
abbrev Steps (p : ℕ) := Fin 4 → ZMod p

def liftParam (z : Param (ZMod p)) : Param ℤ := (z.1.val,fun j => (z.2 j).val)
def reduce (p : ℕ) (z : Param ℤ) : Param (ZMod p) := ((z.1:ZMod p),fun j => (z.2 j:ZMod p))

omit [NeZero p] in
lemma reduce_word (a : Param ℤ) (w : Word) :
    (↑(atWord a w) : ZMod p) = atWord (reduce p a) w := by
  simp [atWord,affine,reduce]

lemma reduce_line (z : Param (ZMod p)) (v : Param ℤ) (n : ZMod p) :
    reduce p (line (liftParam z) v n.val) = z + reduce p ((n.val:ℤ) • v) := by
  apply Prod.ext
  · simp [reduce,line,liftParam]
  · funext j
    simp [reduce,line,liftParam]

variable (g : Cycle G p) (F : Regular.Readout G)

def evaluate (z : Param (ZMod p)) : ℂ :=
  Gowers.cube (fun _ : Word => Regular.pull G g.rep F) z.2 z.1

def along (v : Param ℤ) (z : Param (ZMod p)) (n : ZMod p) : ℂ :=
  cubeReadout F ((cubeModel G 4).project (raw g (liftParam z) v n.val))

lemma along_eq (v : Param ℤ) (z : Param (ZMod p)) (n : ZMod p) :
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

lemma shifted (b : Param (ZMod p)) :
    (𝔼 h : Steps p, 𝔼 x : ZMod p, evaluate g F ((x,h)+b)) =
      Regular.empiricalFour (Regular.pull G g.rep F) := by
  unfold Regular.empiricalFour Gowers.mixed
  apply Fintype.expect_equiv (Equiv.addRight b.2)
  intro h
  exact Fintype.expect_equiv (Equiv.addRight b.1) _ _ (fun _ => rfl)

lemma average (v : Param ℤ) :
    (𝔼 h : Steps p, 𝔼 x : ZMod p, 𝔼 n : ZMod p, along g F v (x,h) n) =
      Regular.empiricalFour (Regular.pull G g.rep F) := by
  have he (h : Steps p) : (𝔼 x : ZMod p, 𝔼 n : ZMod p, along g F v (x,h) n) =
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
end Cyclic.Sharp.Balance
end
