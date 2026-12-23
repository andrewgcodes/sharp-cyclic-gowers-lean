import OrdersTripletCloseJoint

/-! A fixed factor of the original scale covers
the two restorations, the total list and the side lengths. -/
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
def Compact (b A D N : ℕ) :=
  ∀ {n t p e d : ℕ} [NeZero p], N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    d*t ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) → ∀ {W : Vec d} {F : Row 3 (ZMod p) ℝ},
    chain (boxBalls e W) 3 n F →
    ∃ (g : Row 3 (ZMod p) ℝ) (r : ℕ) (U : Vec r), Ordered.D 3 (D*n) g ∧
      r ≤ D*n^3 ∧ ∀ x, IBox (D*n) U (F x - g x)

def finishCost (A C K j L J B : ℕ) :=
  let T := totalBits j L J B
  let W := budget₀ T (K*T) (axisCost j L J B)
  1+A+factor C K T+101*W

lemma final_cost (A C K j L J B n : ℕ) :
    let T := totalBits j L J B
    let q := budget₀ T (K*T) (axisCost j L J B)*n
    A+factor C K T ≤ finishCost A C K j L J B ∧
    10*(10*q)+q ≤ finishCost A C K j L J B*n := by
  intro T q
  change A+factor C K T ≤ 1+A+factor C K T+101*budget₀ T (K*T) (axisCost j L J B) ∧
    10*(10*q)+q ≤ (1+A+factor C K T+101*budget₀ T (K*T) (axisCost j L J B))*n
  rw [add_mul (1+A+factor C K T),mul_assoc 101]
  unfold q
  omega

#print axioms final_cost
end

/-! Ordered three-variable compression on bounded
cyclic groups. The result covers every input, using a single
ordered tag and a single list of real generators. -/
section
set_option maxHeartbeats 6000000 in
theorem three (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) :
    ∃ D N : ℕ, 1 ≤ D ∧ Compact b A D N := by
  obtain ⟨L,J,hL,hJ,pre⟩ := prepare b A hb ha
  let j := 8*b+1
  obtain ⟨B,hB,haxis⟩ := Meet.corners (nameCost j L J) (by unfold nameCost;omega)
  let H := 4*axisCost j L J B + lengthCost j L J B
  obtain ⟨C,N,hC,hprep⟩ := pre H
  obtain ⟨K,N',hK,hret⟩ := Restore.mixed (4*C)
  refine ⟨finishCost A C K j L J B,max N N',by simp only [finishCost];omega,?_⟩
  intro n t p e d _ hN ht ht' hh hd he hp W Z hZ
  have hn := ht.trans ht'
  obtain ⟨F⟩ := board hZ
  obtain ⟨G⟩ := hprep (le_of_max_le_left hN) ht ht' hh hd he hp F
  obtain ⟨V,⟨P⟩⟩ := freeze G hn haxis
  obtain ⟨U,hU⟩ := paid P
  obtain ⟨Q⟩ := select P hn (show 4*axisCost j L J B ≤ H by unfold H;omega) hU
  obtain ⟨r,Y,hY,hp'⟩ := on_pairs Q hn he hp
    (show lengthCost j L J B ≤ H by unfold H;omega) hU (le_of_max_le_right hN) hret
  let T := totalBits j L J B
  obtain ⟨h₁,h₂,h₃,h₄⟩ := size_two (j:=j) (L:=L) (J:=J) (B:=B) hn (K*T) T
  obtain ⟨g,hg,hv⟩ := restore hZ (by omega) hp' h₁ h₂ h₃ h₄ (by omega)
  obtain ⟨h₅,h₆⟩ := final_cost A C K j L J B n
  have hd' : d ≤ A*n^3 := (Nat.le_mul_of_pos_right _ (by omega)).trans hd
  refine ⟨g,d+r,Fin.append W Y,hg.mono (le_trans (Nat.le_add_right _ _) h₆),?_,
    fun x => (hv x).mono h₆⟩
  apply (Nat.add_le_add hd' hY).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ h₅

#print axioms three
end

end Cyclic.Orders.Joint.Triplet
end
