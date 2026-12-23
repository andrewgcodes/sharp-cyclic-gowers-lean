import OrdersMixedReturnPrice

/-! Perform the return with an explicit common progression and label budget. -/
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
def TerminalAt (A M H N : ℕ) :=
  ∀ {n p d r e : ℕ} [NeZero p],
    N ≤ n → 2 ≤ n → r ≤ n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
    ∀ {W : Vec d} {f : Row 2 (ZMod p) (Vec r)},
    Coefficients.chain (boxes r e W) 2 n f → Terminal.Result p 2 r n d M H f

set_option maxHeartbeats 5200000 in
theorem assemble (F : Family n e W f) (hn : 2 ≤ n) (he : e ≤ n)
    (hd : d ≤ A*n^3) (hp : p ≤ 2^(n^2+1)) (hT : labels K ≤ T)
    (hN : N ≤ n) (h : TerminalAt (1+A+4*C) M H N)
    (hq : 1 ≤ q) (hq' : q ≤ 2^(K*n)) (hu : u ≤ C*n^3)
    (D : Checks (T*n) n (labels K*n) ((K*n+n)*Tests.asks 9) u (Cyclic.Orders.Joint.Mixed.scale q f) Y)
    {X : AxisFamily (T*n) Y} (hX : Meet.Bounded _ X)
    (hs : eps (T*n) ≤ pr (SplitEvent D.dummy X)) :
    ∃ (m : ℕ) (V : Vec m), m ≤ rank A C T K H*n^3 ∧
      Restored (bill T K M*n) (bill T K M*n) (bill T K M*n) (bill T K M*n) V f := by
  let l := height T K*n
  have ht : 1 ≤ T*n := Nat.mul_pos (by unfold labels at hT;omega) (by omega)
  obtain ⟨U,⟨G⟩⟩ := Guide.freeze D ht hs
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rates hn he T K
  obtain ⟨g,hg,hμ⟩ := Guide.extend_axes G F (by omega) hq' h₀ h₁ h₂ h₃ h₄
  have hl : extendCost*(room T K*n) = l := (mul_assoc _ _ _).symm
  rw [hl] at hg hμ
  have hb : d+(u+u+u+u) ≤ (1+A+4*C)*l^3 :=
    (old hd hu).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₆ 3))
  have hq₀ : p ≤ 2^(l^2+1) := hp.trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.pow_le_pow_left h₆ 2) _))
  have hfit := h (hN.trans h₆) (hn.trans h₆) (X.size.trans h₅) hb (le_refl _) hq₀ hg
  obtain ⟨E,o,r,V,hE,hr,hv⟩ := Guide.output G ht hX h₅ hfit hμ
  have hret := total F hq hE hv
  obtain ⟨h₇,h₈,h₉,h₁₀⟩ := pay hn he hT M
  exact ⟨_,_,rank_cost hn hd hu X.size hr,enlarge hret h₇ h₈ h₉ h₁₀⟩

#print axioms assemble
end

/-! The mixed case with one prefix and one suffix.
All three label lengths and the error length are linear, and
the same scalar progression of cubic rank works everywhere. -/
section
def MixedBound (A C N : ℕ) :=
  ∀ {n p d e : ℕ} [NeZero p], N ≤ n → 2 ≤ n → d ≤ A*n^3 → e ≤ n →
    p ≤ 2^(n^2+1) → ∀ {W : Vec d} {f : ZMod p → ZMod p → ZMod p → ℝ},
    Family n e W f → ∃ (m : ℕ) (V : Vec m), m ≤ C*n^3 ∧
      Restored (C*n) (C*n) (C*n) (C*n) V f

theorem mixed (A : ℕ) : ∃ C N : ℕ, 1 ≤ C ∧ MixedBound A C N := by
  obtain ⟨K,hK,h⟩ := Mixed.build A
  obtain ⟨T,hT,ht⟩ := Meet.corners (labels K) (by unfold labels;omega)
  obtain ⟨N,C,hC,h'⟩ := h T
  obtain ⟨M,H,N',_,_,h₁⟩ := Terminal.finish (1+A+4*C) (by omega)
  let L := 1+rank A C T K H+bill T K M
  refine ⟨L,max N N',by unfold L;omega,?_⟩
  intro n p d e _ hN hn hd he hp W f F
  obtain ⟨q,r,u,Z,hq,hq',hu,hZ,⟨D⟩⟩ := h' (le_of_max_le_left hN) hn hd he hp F
  obtain ⟨X,hX,hμ⟩ := ht hn le_rfl hZ D.dummy
  obtain ⟨m,V,hm,hV⟩ := assemble F hn he hd hp hT (le_of_max_le_right hN)
    (show TerminalAt (1+A+4*C) M H N' from h₁) hq hq' hu D hX hμ
  have h₂ : bill T K M*n ≤ L*n := Nat.mul_le_mul_right _ (by unfold L;omega)
  exact ⟨m,V,hm.trans (Nat.mul_le_mul_right _ (by unfold L;omega)),enlarge hV h₂ h₂ h₂ h₂⟩

#print axioms mixed
end

end Cyclic.Orders.Joint.Restore
end
