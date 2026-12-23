import OrdersTripletOldStack

/-! Choose the local models simultaneously over the
retained prefixes. The index used for the agreement of a model
is a first-variable input, independent of the horizontal argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}
variable {L J H B N : ℕ}
open NearFour (TripleTest AxisFamily)
open NearFour.PairProof (SplitEvent Tags)
open Rect (Box Samples fixBox)
variable {F : Board n e W f} {G : Prepared j L J H C F} {x : ZMod p}
open NearFour.PairProof (Included Surface leg Slot)
variable {V : ZMod p → Vec G.R} {P : Panel G B V}
open Stencil (mix mix_eval mix_length mix_valid)
variable {U : Vec (combined G.R)} {R : Base P U x} (M : Model R)
open NearFour.Formal (Valid)
open NearFour.Three (box_neg)
variable {y y' : ZMod p}
open NearFour.Slope (alt4)
variable {q : Trio (ZMod p)} {φ : Grid p}
open Cyclic.Orders.Joint.Guide (Named)
open Cyclic.Orders.Joint.Mixed (Leaf)
open Walks (Palette)

section
abbrev Chart (P : Panel G B V) (U : Vec (combined G.R)) (x : ZMod p) :=
  Σ R : Base P U x, Model R

abbrev Atlas (P : Panel G B V) (U : Vec (combined G.R)) :=
  ∀ x, P.dense x → Chart P U x

theorem select (P : Panel G B V) (hn : 2 ≤ n) (hH : 4*axisCost j L J B ≤ H)
    (hU : Paid P U) : Nonempty (Atlas P U) := by
  let Q := fun x h => (base P hn hH hU (x:=x) h).some
  exact ⟨fun x h => ⟨Q x h,(model (Q x h) hn).some⟩⟩

def active (Q : Atlas P U) (x a : ZMod p) := ∃ h : P.dense x, (Q x h).2.cell a

def readout (Q : Atlas P U) (x : ZMod p) :=
  if h : P.dense x then (Q x h).2.val else 0

lemma readout_eq (Q : Atlas P U) (h : P.dense x) :
    readout Q x = (Q x h).2.val := dif_pos h

lemma active_mass (Q : Atlas P U) (hn : 2 ≤ n) :
    eps (width j L J B n+6*(4*width j L J B n)) ≤
      pr (fun z : ZMod p × ZMod p => active Q z.1 z.2) := by
  apply Return.join P.dense (active Q) (P.many hn)
  intro x hx
  exact (Q x hx).2.retained.trans (Cube.pr_mono fun _ h => ⟨hx,h⟩)

lemma readout_leaf (Q : Atlas P U) (h : P.dense x) :
    Nonempty (Leaf (Stencil.bits (width j L J B n)) (n+7) U (readout Q x)) := by
  rw [readout_eq Q h]
  let M := (Q x h).2
  exact ⟨⟨_,M.co,M.coeff,M.tuple.mono (by unfold Stencil.bits;omega),M.reg,fun _ _ => rfl⟩⟩

#print axioms select
#print axioms active_mass
#print axioms readout_leaf
end

/-! Use one horizontal partition for all active first indices in an additive quadruple. -/
section
def four (Q : Atlas P U) (q : Trio (ZMod p)) (a : ZMod p) :=
  active Q q.1 a ∧ active Q q.2.1 a ∧ active Q q.2.2 a ∧ active Q (q.1+q.2.1-q.2.2) a

def price4 (n j k : ℕ) := ((n+n)*j+(n+n)*j) + k*4

lemma four_entries {Q : Atlas P U} (ha : four Q q a) :
    ∀ i : Fin 4, active Q (entries q i) a := by
  intro i
  fin_cases i
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2.1
  · exact ha.2.2.2

def digitTag (Q : Atlas P U) (x : ZMod p) (y : ZMod p) : Idx (width j L J B n) :=
  if h : P.dense x then (Q x h).1.axis.tag y else ⟨0,by positivity⟩

def mark (Q : Atlas P U) (q : Trio (ZMod p)) (y : ZMod p) (i : Fin 4) :=
  (digitTag Q (entries q i) y,(G.input (entries q i)).tag y)

theorem common {Q : Atlas P U} (ha : four Q q a)
    (ht : mark Q q y = mark Q q y') :
    ∀ i, Nonempty (Bill a (entries q i) y y' P
      (readout Q (entries q i) y a-readout Q (entries q i) y' a)) := by
  intro i
  obtain ⟨hx,hc⟩ := four_entries ha i
  rw [readout_eq Q hx]
  obtain ⟨hh,hv⟩ := Prod.mk.inj (congrFun ht i)
  unfold digitTag at hh
  rw [dif_pos hx,dif_pos hx] at hh
  exact bill _ hc hh hv

#print axioms common
end

/-! Matching first labels give a single horizontal
partition, chosen before any first index, on which all four
actual models satisfy the signed estimate. -/
section
variable (Q : Atlas P U)

def payment (n j L J B : ℕ) := price4 n j (width j L J B n + J*n)

theorem direct (hn : 2 ≤ n) (he : e ≤ n) (hH : lengthCost j L J B ≤ H)
    (hU : Paid P U) :
    ∃ c : ZMod p → ZMod p → Idx (n*j+n*j), ∀ q, Matched c q →
      ∃ tag : ZMod p → Idx (payment n j L J B), ∀ a, four Q q a → ∀ y y', tag y = tag y' →
        IBox n U (alt4 (readout Q) q y a - alt4 (readout Q) q y' a) := by
  obtain ⟨c,hc⟩ := stack_key G hn he
  refine ⟨c,?_⟩
  intro q hq
  obtain ⟨v,hv⟩ := hc q hq
  let I := Idx ((n+n)*j+(n+n)*j) × (Fin 4 → Idx (width j L J B n) × Idx (J*n))
  have hI : Fintype.card I = 2^payment n j L J B := by
    simp only [I,Idx,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add,← pow_mul]
    rfl
  let σ := Fintype.equivFinOfCardEq hI
  refine ⟨fun y => σ (v y,mark Q q y),?_⟩
  intro a ha y y' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective h)
  let L₀ := fun i => (common ha h₂ i).some
  have ht : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hh := coupled L₀ hn hH ht (by decide) small_signs (hv _ _ h₁)
  apply hU.1
  apply P.includes
  rw [expand4] at hh
  convert hh using 1
  simp [entries,alt4]
  ring

#print axioms direct
end

end Cyclic.Orders.Joint.Triplet
end
