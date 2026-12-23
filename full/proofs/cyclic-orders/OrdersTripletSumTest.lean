import OrdersTripletBillsActual

/-! A polynomial list of prefixes costs an additive
bit allowance. Both words are scaled by the same signed
coefficient at each prefix. -/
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
variable {X : Fin u → ZMod p} {v : Fin u → ℝ} {c : Fin u → ℤ}
    (L₀ : ∀ i, Bill a (X i) y y' P (v i))

section
def lengthCost (j L J B : ℕ) := 5+3*axisCost j L J B+B+J

lemma ensure (hn : 2 ≤ n) (hh : lengthCost j L J B ≤ H) :
    n + pointCost j L J B n ≤ H*n ∧ B*n+J*n+4*n ≤ H*n := by
  have h := Nat.mul_le_mul_right n hh
  unfold lengthCost at h
  simp only [add_mul,mul_assoc] at h
  unfold pointCost width
  omega

lemma scale_short {w : Formal (ZMod p)} {k : ℤ} (hk : k.natAbs ≤ 2^n)
    (hw : w.length ≤ 2^(l+b)) (hh : n+l ≤ N) :
    (k • w).length ≤ 2^(N+b) := by
  rw [Formal.length_zsmul]
  apply (Nat.mul_le_mul hk hw).trans
  rw [← pow_add,← add_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hh _)

lemma total_cost (hu : u ≤ 2^n) (hc : ∀ i, (c i).natAbs ≤ 1) : cost c ≤ 2^n := by
  unfold cost
  exact (sum_le_sum (s:=univ) (fun i _ => hc i)).trans (by simpa using hu)

def signed (c : Fin u → ℤ) (w : Fin u → Formal (ZMod p)) := fun i => c i • w i

lemma observe_exchange (c : Fin u → ℤ) (i w : Fin u → Formal (ZMod p)) (g : Grid p) :
    observe z X (signed c w) g - observe z X (signed c i) g =
      -eval (fun t => exchange g (X t) z (i t) (w t)) c := by
  simp only [observe,signed,Formal.eval_zsmul,eval,exchange,smul_sub,sum_sub_distrib,neg_sub]

#print axioms ensure
#print axioms observe_exchange
end

/-! Transfer agreement of one old row to the
sum of the actual measured observations. The total allowance
depends only on the initial list and the chosen scale factors. -/
section
def firstWord := fun i => (L₀ i).i
def nextWord := fun i => (L₀ i).w

lemma split_sum (g : Grid p) :
    eval (fun i => valueGap P (X i) y y' g (L₀ i).i (L₀ i).w) c =
      eval (fun i => exchange g (X i) G.z (L₀ i).i (L₀ i).w) c -
        (P.D*P.q) • eval (fun i => diffInput g (X i) G.z y y') c := by
  unfold valueGap eval
  rw [smul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_sub,smul_comm (c i) (P.D*P.q)]

theorem compare_sum (g : Grid p) (hn : 2 ≤ n) (hh : lengthCost j L J B ≤ H)
    (hc : cost c ≤ 2^n)
    (hg : ∀ i, IBox (pointCost j L J B n+1+J*n) W
      (valueGap P (X i) y y' g (L₀ i).i (L₀ i).w))
    (he : IBox (4*n) W (eval (fun i => diffInput g (X i) G.z y y') c)) :
    IBox (commonCost L J H n+1) W
      (observe G.z X (signed c (nextWord L₀)) g - observe G.z X (signed c (firstWord L₀)) g) := by
  obtain ⟨h₁,h₂⟩ := ensure hn hh
  have h := Wide.grouped hg hc
  rw [split_sum] at h
  have hs : P.D*P.q ≤ 2^(B*n+J*n) := by rw [pow_add];exact Nat.mul_le_mul P.dsmall P.qsmall
  have h' := Digits.rescale he hs h₂
  have hi : n+(pointCost j L J B n+1+J*n) ≤ commonCost L J H n :=
    by unfold commonCost price;omega
  have hj : H*n ≤ commonCost L J H n := by unfold commonCost price;omega
  have hv := NearFour.Three.box_add (h.mono hi) (h'.mono hj)
  rw [sub_add_cancel] at hv
  rw [observe_exchange]
  exact box_neg hv

#print axioms split_sum
#print axioms compare_sum
end

/-! Use the three-role estimate on the common
partner triple. Every prefix contributes to the same total,
so the conclusion uses one unchanged list. -/
section
def OnStack (G : Prepared j L J H C F) (X : Fin u → ZMod p) (c : Fin u → ℤ) (y y' : ZMod p) :=
  ∀ i, IBox (4*n) W (eval (fun t => diffInput (f (G.first.a i)) (X t) G.z y y') c) ∧
    IBox (4*n) W (eval (fun t => diffInput (F.P (G.first.c i)) (X t) G.z y y') c)

include L₀ in
set_option maxHeartbeats 4200000 in
theorem coupled (hn : 2 ≤ n) (hh : lengthCost j L J B ≤ H) (hu : u ≤ 2^n) (hu' : 1 ≤ u)
    (hc : ∀ i, (c i).natAbs ≤ 1) (hs : OnStack G X c y y') :
    IBox n (G.second.U P.o) (eval v c) := by
  let i := signed c (firstWord L₀)
  let w := signed c (nextWord L₀)
  have hm : Match G.first (commonCost L J H n+1) (sample F G.z X w - sample F G.z X i) := by
    intro t
    exact ⟨compare_sum L₀ _ hn hh (total_cost hu hc) (fun i => (L₀ i).first t) (hs t).1,
      compare_sum L₀ _ hn hh (total_cost hu hc) (fun i => (L₀ i).second t) (hs t).2⟩
  have hb (i) : (c i).natAbs ≤ 2^n := (hc i).trans Nat.one_le_two_pow
  have hw := (ensure hn hh).1
  have hp := G.roles.pay (k:=n) (l:=H*n+J*n) G.charge (room hn G.initial 1 1 J H).1 G.price
    (a:=P.trio a) (L₀ ⟨0,hu'⟩).active.1 (x:=X) (i:=i) (j':=w) (v:=w) (z:=G.z)
    hu (fun i => (L₀ i).active.2) (fun i => (L₀ i).one.zsmul _)
    (fun i => (L₀ i).two.zsmul _) (fun i => (L₀ i).three.zsmul _)
    (fun i => scale_short (hb i) (L₀ i).cost₁ hw)
    (fun i => scale_short (hb i) (L₀ i).cost₂ hw)
    (fun i => scale_short (hb i) (L₀ i).cost₂ hw) hm hm
  rw [P.sum] at hp
  have he : v = fun t => term f (X t) G.z (L₀ t).i (L₀ t).w (P.trio a) :=
    funext fun t => (L₀ t).eq
  rw [he]
  simpa only [observe,i,w,signed,firstWord,nextWord,Formal.eval_zsmul,term,eval,
    smul_add,sum_add_distrib] using hp

#print axioms coupled
end

end Cyclic.Orders.Joint.Triplet
end
