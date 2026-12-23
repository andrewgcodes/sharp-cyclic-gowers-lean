import OrdersBothScale

/-! One plane with the two coordinates in the order
of the comparison lemma. Keep the opposite slope unless
that coordinate was already constant on coarse classes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}


def transverse (π : Vec d →+ G) (m : ℕ) (P : ZMod p × ZMod p → Prop)
    (f : ZMod p → ZMod p → G) (A : Data n K C Z) (frozen : Prop) :=
  if frozen then Coarse π m (swapSet P) A.coarse (Function.swap f)
  else ∃ Y V, Row π m (swapSet P) (Function.swap f) A.fine A.coarse Y V

def den (w : ℕ) := 1040706*w+12
def retained (w v n : ℕ) := 1040746*w+13+(2*(v+4*n)+1)
def err (w m : ℕ) := 1500000*w+m+50
def errorCost (w v n m : ℕ) := max (secondCost n m (94*w) (den w) (err w m))
    (residualCost v n m+1)

def Fit (π : Vec d →+ G) (P : ZMod p × ZMod p → Prop)
    (f : ZMod p → ZMod p → G) (F : ZMod p → Coeff r →+ G)
    (A : Data n K C Z) (frozen : Prop) (w v m : ℕ) :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^den w ∧ ∃ T,
    (∀ z, T z → P z) ∧ eps (retained w v n) ≤ pr T ∧
    transverse π (errorCost w v n m) T (fun s t => q • remove f F A.fine s t) A frozen

set_option maxHeartbeats 2000000 in
theorem fresh (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+4*n)+3 ≤ w)
    (h₀ : Row π m P f A.fine A.coarse F U)
    (h₁ : Row π m (swapSet P) (Function.swap f) A.fine A.coarse Y V)
    (hp : eps v ≤ pr P)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    Fit π P f F A False w v m := by
  have hK : 2 ≤ laterBase w := Nat.le_self_pow (by omega : 94*w ≠ 0) _
  have hn : 2^n ≤ laterBase w := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 94*w)
  let A' := A.later hK hC hn hz
  have hh : Plane.represents π m A'.fine A'.coarse P f F Y U V :=
    fun s t ht => ⟨h₀ s t ht,h₁ t s ht⟩
  obtain ⟨q,hq,hq',a,b,T,ht,hμ,he⟩ := A'.common_model hz hst hC hw hh hp hdiv hl hL
  have hs : Plane.represents π m A'.fine A'.coarse T f F Y U V :=
    fun s t he => hh s t (ht _ he)
  obtain ⟨_,Y',W',hy⟩ := Joint.Scale.middle (w:=94*w) A' hz hK hC hs hq' he
  refine ⟨q,hq,hq',T,ht,hμ,?_⟩
  rw [transverse,if_neg (by simp : ¬ False)]
  exact ⟨Y',W',hy.weaken (le_max_left _ _) (fun _ => id)⟩

#print axioms fresh
end Cyclic.Orders.Joint.Preserve
end
