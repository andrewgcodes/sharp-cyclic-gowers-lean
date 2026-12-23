import OrdersCrossingHistory

/-! One numerical choice simultaneously advances the
correlation estimate and the comparison at all requested
points. The comparison is uniform over later histories. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)
variable {T N B k : ℕ} {δ ε : ℝ}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable {R S : X p (r+2) → X p (r+2) → Prop}


variable [Fact (Nat.Prime p)]
variable {f : ZMod p → ℂ}

def TestList.rotate (L : TestList p (r+1) I) (m J : ℕ) (d : Draw p) (q : ZMod p) :=
  L.step (finRotate (r+1)).symm m (J+J) d q

lemma TestList.rotate_score (L : TestList p (r+1) I)
    (hf : Bdd f) (hj : Fintype.card I ≤ 2^J) (hp : requiredSize (k+1) m J ≤ p)
    (hs : eps m ≤ (𝔼 v, avg f v * conj (L.test v)).re) :
    ∃ d q, eps (moveCost m) ≤
      (𝔼 v, avg f v * conj ((L.rotate m J d q).test v)).re :=
  L.step_gain (finRotate (r+1)).symm hf (next_count hj) ((max_le_iff.mp hp).1) hs

theorem TestList.rotate_tracks (L : TestList p (r+1) I) (hδ : 0 ≤ δ)
    (he : pullOnce m J d q (L.tracks (k+1) δ) v w) :
    (L.rotate m J d q).tracks k ((stepFactor m J:ℝ)*δ) v w := by
  rw [stepFactor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  exact L.turn_tracks (B:=powerSize (16*m+5) (J+J)) hδ he

theorem TestList.propagate (L : TestList p (r+1) I) (s : History p) (hδ : 0 ≤ δ)
    (he : pullCalls ((d,q)::s) m J (L.tracks (k+1) δ) v w) :
    pullCalls s (moveCost m) (J+J)
      ((L.rotate m J d q).tracks k ((stepFactor m J:ℝ)*δ)) v w :=
  pull_mono s (fun _ _ => L.rotate_tracks hδ) he

#print axioms TestList.rotate_score
#print axioms TestList.rotate_tracks
#print axioms TestList.propagate

end Cyclic.Orders.Joint.Crossing
end
