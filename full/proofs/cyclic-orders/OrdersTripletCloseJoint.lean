import OrdersTripletGlueExtend

/-! The scale of the mixed call dominates the initial
scale. This lets its coefficient and rank hypotheses be checked
before recovering the original table. -/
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
open Ordered (extendCost)
open Cyclic.Orders.Joint.Mixed (Family)
open Cyclic.Orders.Joint.Restore (MixedBound)
variable (Q : Atlas P U)

section
lemma size_zero (j L J B n : ℕ) :
    n ≤ totalBits j L J B*n ∧ length₀ (mergeCost j L J B*n) ≤ totalBits j L J B*n := by
  rw [← total_bits]
  have h : n ≤ mergeCost j L J B*n :=
    Nat.le_mul_of_pos_left _ (by unfold mergeCost;omega)
  unfold extendCost length₀
  norm_num [Ordered.vanishCost]
  omega

lemma size_one (h : n ≤ l) (hu : m ≤ C*n^3) : combined m ≤ (4*C)*l^3 := by
  have hm := hu.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 3))
  unfold combined
  rw [mul_assoc]
  omega

def budget₀ (T K D : ℕ) := 10+4*(T+6*(4*D)+K+K)+4*D+K

lemma size_two (hn : 2 ≤ n) (K T : ℕ) :
    let c := budget₀ T K (axisCost j L J B)*n
    n+n ≤ c ∧ residualCost (T*n+6*(4*width j L J B n)) (K*n) ≤ c ∧
      recoverBits j L J B n (K*n) ≤ c ∧ max (n+1) (K*n) ≤ c := by
  intro c
  have h : nameCost j L J*n ≤ axisCost j L J B*n :=
    Nat.mul_le_mul_right _ (by unfold axisCost charge;omega)
  unfold c budget₀ residualCost recoverBits anchorBits width
  simp only [add_mul,mul_assoc]
  omega

#print axioms size_zero
#print axioms size_one
#print axioms size_two
end

/-! Use the mixed return on the whole table and
restrict back to retained pairs. The output is a statement
about the original, unscaled slices. -/
section
variable {K : ℕ}

def factor (C K T : ℕ) := 4*C+K*T^3

include Q in
set_option maxHeartbeats 4200000 in
theorem on_pairs (hn : 2 ≤ n) (he : e ≤ n) (hp : p ≤ 2^(n^2+1))
    (hH : lengthCost j L J B ≤ H) (hU : Paid P U) (hN : N ≤ n)
    (h : MixedBound (4*C) K N) :
    let T := totalBits j L J B
    ∃ (r : ℕ) (Y : Vec r), r ≤ factor C K T*n^3 ∧
      Partial (residualCost (T*n+6*(4*width j L J B n)) (K*T*n))
        (recoverBits j L J B n (K*T*n)) (max (n+1) (K*T*n)) Y f := by
  intro T
  obtain ⟨g,⟨hg⟩,hμ⟩ := reassemble Q hn he hH hU
  obtain ⟨h₁,h₂⟩ := size_zero j L J B n
  have h₃ := size_one h₁ G.size
  have hm := hp.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
    (Nat.pow_le_pow_left h₁ 2) 1))
  obtain ⟨m,E,hE,hg'⟩ := h (hN.trans h₁) (hn.trans h₁) h₃ h₂ hm hg
  rw [mul_assoc K]
  refine ⟨_,_,?_,retain hn (common_mass Q hμ) (by unfold T;omega) hg'⟩
  have hu := size_one le_rfl G.size
  apply (Nat.add_le_add hu hE).trans
  change 4*C*n^3+K*(T*n)^3 ≤ factor C K T*n^3
  unfold factor
  exact le_of_eq (by ring)

#print axioms on_pairs
end

end Cyclic.Orders.Joint.Triplet
end
