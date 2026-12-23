import OrdersCrossingGenerators

/-! All sampled calls from a pair of points on a common
diagonal lie in one integer box. The two evaluations use
the same offsets and the same set of moving coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable {m J : ℕ} {s : History p}


variable [Fact (Nat.Prime p)]

theorem LinesIn.pull (h : LinesIn U L x y v w) (s : History p)
    (hs : ∀ z ∈ generators s, z ∈ Set.range U)
    (hl : requiredSize s.length m J ≤ 2^L)
    {R : X p (r+2) → X p (r+2) → Prop}
    (hr : ∀ v' w', LinesIn U (L+3*s.length) x y v' w' → R v' w') :
    pullCalls s m J R v w := by
  induction s generalizing m J R with
  | nil =>
    rw [pullCalls]
    exact hr v w (h.mono (Nat.le_add_right _ _))
  | cons z s ih =>
    obtain ⟨d,q⟩ := z
    obtain ⟨hd,hs'⟩ := generator_split hs
    rw [List.length_cons] at hl hr
    obtain ⟨ht,hn,hl'⟩ := sizes_split (s:=s) hl
    rw [pullCalls]
    refine ih hs' hl' ?_
    intro v' w' hv a
    have hpow : 2^L ≤ (2:ℕ)^(L+3*s.length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    exact hr _ _ ((hv.call hd (ht.trans hpow) (hn.trans hpow) a).mono (by omega))

theorem pull_diagonal (s : History p)
    (hs : ∀ z ∈ generators s, z ∈ Set.range U)
    (hl : requiredSize s.length m J ≤ 2^L)
    {a : X p (r+2)} (ha : ∀ i, a i ∈ Set.range U)
    {R : X p (r+2) → X p (r+2) → Prop}
    (hr : ∀ v' w', LinesIn U (L+3*s.length) x y v' w' → R v' w') :
    pullCalls s m J R (fun i => a i+x) (fun i => a i+y) :=
  LinesIn.pull (fun i => Along.moving (listed (ha i))) s hs hl hr

#print axioms LinesIn.pull
#print axioms pull_diagonal

end Cyclic.Orders.Joint.Crossing
end
