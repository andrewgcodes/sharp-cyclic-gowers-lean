import OrdersMixedRestoreUnpack

/-! Every scale used in the suffix extension is linear
in the original bit budget. The two rank contributions have the
same cubic upper bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Restore
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}
open Cyclic.Orders.Joint.Guide (cross Named Pay)
open Cyclic.Orders.Joint.Mixed (scale Family)
open Cyclic.Orders.Joint.Guide (Frozen)
open Cyclic.Orders.Joint.Mixed (Checks labels)
open Ordered (extendCost)
variable {A C T M H K L N q u : ℕ} {f : ZMod p → ZMod p → ZMod p → ℝ}

section
def tailBits (K : ℕ) := (K+1)*Tests.asks 9

def room (T K : ℕ) := 20+4*T+K+144*tailBits K
def height (T K : ℕ) := extendCost*room T K

lemma rates (hn : 2 ≤ n) (he : e ≤ n) (T K : ℕ) :
    4*(T*n) ≤ room T K*n ∧ n+(n+n) ≤ room T K*n ∧
    144*((K*n+n)*Tests.asks 9) ≤ room T K*n ∧
    n+(n+n)+Guide.side (T*n) (K*n) n e ≤ height T K*n ∧ n+8 ≤ height T K*n ∧
    T*n ≤ height T K*n ∧ n ≤ height T K*n := by
  have hh : (K*n+n)*Tests.asks 9 = tailBits K*n := by unfold tailBits;ring
  rw [hh]
  unfold height room Guide.side extendCost
  simp only [add_mul,mul_assoc]
  omega

def rank (A C T K H : ℕ) := A+4*C+H*(1+(A+4*C)+T*(height T K)^2)

lemma old (hd : d ≤ A*n^3) (hu : u ≤ C*n^3) : d+(u+u+u+u) ≤ (A+4*C)*n^3 := by
  rw [add_mul,mul_assoc]
  omega

lemma rank_cost (hn : 2 ≤ n) (hd : d ≤ A*n^3) (hu : u ≤ C*n^3) (hr : r ≤ T*n)
    (hm : m ≤ u+u+u+u + H*(1+(d+(u+u+u+u))+r*(height T K*n)^2)) :
    d+m ≤ rank A C T K H*n^3 := by
  have h₁ : r*(height T K*n)^2 ≤ T*(height T K)^2*n^3 :=
    (Nat.mul_le_mul_right _ hr).trans_eq (by ring)
  have h₂ := old hd hu
  have h₃ : 1+(d+(u+u+u+u))+r*(height T K*n)^2 ≤ (1+(A+4*C)+T*(height T K)^2)*n^3 := by
    rw [add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) h₂) h₁
  have h₄ := Nat.mul_le_mul_left H h₃
  unfold rank
  rw [add_mul, mul_assoc H]
  omega

#print axioms rates
#print axioms rank_cost
end

/-! A single final budget covers the three levels
of labels and the side of the final progression. -/
section
def bill (T K M : ℕ) := 20+10*T+200*tailBits K+(10+10*M)*height T K

lemma pay (hn : 2 ≤ n) (he : e ≤ n) (hT : labels K ≤ T) (M : ℕ) :
    let s := height T K*n
    let b := (K*n+n)*Tests.asks 9
    let j := labels K*n
    let u := bill T K M*n
    s+M*s+1+(n+n) ≤ u ∧
    n+n+(T*n+(j+j)+(T*n+(j+j))) ≤ u ∧
    n+n+(36*b+(36*b+(M*s+M*s))+(36*b+(36*b+(M*s+M*s)))) ≤ u ∧
    max (n+e+2+1) (max (2*(T*n)+n+2) ((2+M)*s+1+1)+1) ≤ u := by
  intro s b j u
  have hj : j ≤ T*n := Nat.mul_le_mul_right _ hT
  have hb : b = tailBits K*n := by unfold b tailBits;ring
  have hu : u = 20*n + 10*(T*n) + 200*b + 10*s+10*(M*s) := by rw [hb];unfold u s bill;ring
  rw [hu]
  simp only [add_mul]
  omega

omit [NeZero p] in
lemma expand {φ : ZMod p → ZMod p → ℝ} (hp : Pay j k b U φ)
    (hj : j ≤ N) (hk : k ≤ N) (hb : b ≤ N) : Pay N N N U φ := by
  obtain ⟨u,v,h⟩ := hp
  refine ⟨Batch.widen hj ∘ u,Batch.widen hk ∘ v,?_⟩
  intro y z hy x x' hx
  exact (h y z (Batch.widen_inj hk hy) x x' (Batch.widen_inj hj hx)).mono hb

omit [NeZero p] in
lemma enlarge (hh : Restored l j k b U f)
    (hl : l ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hb : b ≤ N) :
    Restored N N N N U f := by
  obtain ⟨P,hP⟩ := hh
  refine ⟨P ∘ Batch.shrink hl,?_⟩
  intro x
  obtain ⟨i,hi⟩ := hP x
  refine ⟨Batch.widen hl i,?_⟩
  rw [Function.comp_apply,Batch.shrink_widen]
  exact expand hi hj hk hb

#print axioms enlarge
#print axioms pay
end

end Cyclic.Orders.Joint.Restore
end
