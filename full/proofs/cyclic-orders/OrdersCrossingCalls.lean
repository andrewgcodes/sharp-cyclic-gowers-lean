import OrdersCrossingEntries

/-! List the arguments of a single pivot exchange. The
public columns are read at the current point, the anchor
or the sampled progression. Only filter evaluations call
the preceding mixture. -/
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
variable [Fact (Nat.Prime p)]
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}


abbrev ColumnSite (N : ℕ) := Option (Option (Fin N))
abbrev MixtureSite (T N : ℕ) := Fin N × Fin T × Bool
abbrev Call (T N : ℕ) := (ColumnSite N × Bool) ⊕ MixtureSite T N

def location (d : Draw p) (q : ZMod p) (v : X p (r+2)) : ColumnSite N → ZMod p
  | none => q + v 0
  | some none => q
  | some (some l) => site d.2.2.2.2.2 l

def mixtureAt (d : Draw p) (a : MixtureSite T N) (v : X p (r+2)) : X p (r+2) :=
  if a.2.2 then oldPoint v (lastStep v+d.1) (sampleSite d a.1 a.2.1)
  else oldPoint v d.1 (sampleSite d a.1 a.2.1+d.2.1)

def callAt (d : Draw p) (q : ZMod p) (a : Call T N) (v : X p (r+2)) : X p (r+2) :=
  match a with
  | .inl (s,b) => oldPoint v (location d q v s)
      (if b then d.2.2.1 + lastStep v else d.2.2.1)
  | .inr i => mixtureAt d i v

lemma call_count (T N : ℕ) :
    Fintype.card (Call T N) = (N+2)*2 + N*(T*2) := by
  simp only [Call,ColumnSite,MixtureSite,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin]

theorem mixture_agrees (h : agrees k v w) (d : Draw p) (a : MixtureSite T N) :
    agrees (k+1) (mixtureAt d a v) (mixtureAt d a w) := by
  unfold mixtureAt
  split <;> exact agrees_old h _ _ _

#print axioms call_count
#print axioms mixture_agrees

end Cyclic.Orders.Joint.Crossing
end
