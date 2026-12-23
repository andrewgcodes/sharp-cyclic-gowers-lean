import OrdersTripletExtendTransfer

/-! One linear bit budget covers four axis labels,
four measurement labels and all the row and prototype keys.
It is independent of the side length requested of the test. -/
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
variable (Q : Atlas P U)

section
def mergeCost (j L J B : ℕ) := 10+10000*axisCost j L J B+10*j+10*J

lemma merge_rates (hn : 2 ≤ n) (j L J B : ℕ) :
    let w := width j L J B n
    let l := mergeCost j L J B*n
    1 ≤ l ∧ n+7 ≤ l ∧ n*j+n*j ≤ l ∧ Stencil.bits w ≤ l ∧
    w+6*(4*w) ≤ l ∧ payment n j L J B ≤ l := by
  simp only [width,mergeCost,payment,price4,Stencil.bits]
  rw [mul_comm (_+J*n) 4]
  simp only [add_mul,mul_add,mul_assoc,mul_comm n j]
  omega

def totalBits (j L J B : ℕ) := extendCost * length₀ (mergeCost j L J B)

lemma total_bits (j L J B n : ℕ) :
    extendCost * length₀ (mergeCost j L J B*n) = totalBits j L J B*n := by
  unfold totalBits length₀
  simp only [mul_assoc]

#print axioms merge_rates
#print axioms total_bits
end

/-! Realize the partial model as a mixed family on
all inputs. For each retained prefix the complete modeled row
is preserved as a function, including the full suffix. -/
section
theorem reassemble (hn : 2 ≤ n) (he : e ≤ n) (hH : lengthCost j L J B ≤ H)
    (hU : Paid P U) :
    ∃ g, Nonempty (Family (totalBits j L J B*n) (length₀ (mergeCost j L J B*n)) U g) ∧
      eps (totalBits j L J B*n) ≤ pr (fun x => (∃ a, active Q x a) ∧ g x = readout Q x) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := merge_rates hn j L J B
  obtain ⟨c,hc⟩ := direct Q hn he hH hU
  rw [← total_bits]
  refine transfer (Q:=readout Q) h₀ h₃ h₁ (by omega : n ≤ mergeCost j L J B*n)
    ((eps_le h₄).trans (active_mass Q hn)) ?_ (fun a b => Batch.widen h₂ (c a b)) ?_
  · intro x a ha
    obtain ⟨h,_⟩ := ha
    exact readout_leaf Q h
  intro q hq
  obtain ⟨u,hu⟩ := hc q (Batch.widen_inj h₂ hq)
  exact ⟨Batch.widen h₅ ∘ u,fun a ha y z hy => hu a ha y z (Batch.widen_inj h₅ hy)⟩

theorem common_mass {g : ZMod p → ZMod p → ZMod p → ℝ}
    (hp : eps k ≤ pr (fun x => (∃ a, active Q x a) ∧ g x = readout Q x)) :
    eps (k+6*(4*width j L J B n)) ≤
      pr (fun z : ZMod p × ZMod p => active Q z.1 z.2 ∧ g z.1 = readout Q z.1) := by
  refine Return.join _ (fun x a => active Q x a ∧ g x = readout Q x) hp ?_
  rintro x ⟨⟨a,h,_⟩,he⟩
  exact (Q x h).2.retained.trans (Cube.pr_mono fun _ hy => ⟨⟨h,hy⟩,he⟩)

#print axioms reassemble
#print axioms common_mass
end

end Cyclic.Orders.Joint.Triplet
end
