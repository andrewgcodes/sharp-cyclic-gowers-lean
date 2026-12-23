import OrdersDropExactFourEntropy
import OrdersNetworkNearFourPower

/-! Telescoping fresh comparisons charge the two latest noise entropies
only. This allows dimension to enter the displacement cost separately
from the input density. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Fresh
open Law

variable {G : Type} [Fintype G] [AddCommGroup G]
  {A : Finset G} {X Y Z : Law G} {m : ℕ}

lemma dif_cross (X Y Z W : Law G) :
    (X.conv Z).dif (Y.conv W) = (X.dif Y).conv (Z.dif W) := by
  simp only [Law.dif,opp_conv]
  exact conv_cross _ _ _ _

lemma copies_conv (X Y : Law G) (m : ℕ) :
    copies (X.conv Y) m = (copies X m).conv (copies Y m) := by
  induction m with
  | zero => rw [copies_zero]; rfl
  | succ m ih =>
    rw [copies,ih,conv_cross]
    rfl

lemma copies_dif (X Y : Law G) (m : ℕ) :
    (copies X m).dif (copies Y m) = copies (X.dif Y) m := by
  induction m with
  | zero =>
    apply Law.avg_ext
    intro f
    simp [copies]
  | succ m ih => rw [copies,copies,dif_cross,ih]; rfl

lemma extra (X Y Z : Law G) (m : ℕ) :
    let U := copies (X.conv Z) m
    let V := copies (Y.conv Z) m
    (((U.conv Z).dif (V.conv Z)).conv (Z.dif Z)).H - (U.dif V).H ≤
      (copies (Z.dif Z) (m+2)).H - (copies (Z.dif Z) m).H := by
  dsimp only
  rw [dif_cross,copies_dif,dif_cross,copies_conv,Law.conv_comm (copies (X.dif Y) m),
    Law.conv_assoc _ (Z.dif Z),copies_add _ m 2,
    show copies (Z.dif Z) 2 = (Z.dif Z).conv (Z.dif Z) by rw [copies,copies_one]]
  exact Law.diminish _ _ _

def sumH (X Y : Law G) (m : ℕ) := (copies X m).H + (copies Y m).H
def change (X Y : Law G) (m : ℕ) := sumH X Y m - sumH X Y 1

def deviation (X Y : Law G) (m : ℕ) :=
  1000 * ((copies X m).dif (copies Y m)).H - 501 * sumH X Y m

lemma Opt.incr (h : Opt A Z X Y) (m : ℕ) :
    deviation (X.conv Z) (Y.conv Z) (m+1) ≤ deviation (X.conv Z) (Y.conv Z) m +
      1000 * ((copies (Z.dif Z) (m+2)).H - (copies (Z.dif Z) m).H) := by
  let U := copies (X.conv Z) m
  let V := copies (Y.conv Z) m
  have hu : copies (X.conv Z) (m+1) = X.conv (U.conv Z) := by
    rw [copies_left,conv_assoc,conv_comm Z U]
  have hv : copies (Y.conv Z) (m+1) = Y.conv (V.conv Z) := by
    rw [copies_left,conv_assoc,conv_comm Z V]
  have hi := h.step (U.conv Z) (V.conv Z)
  have hh := extra X Y Z m
  have h₁ := U.cost_nonneg Z
  have h₂ := V.cost_nonneg Z
  unfold Law.cost at h₁ h₂
  unfold deviation sumH
  rw [hu,hv]
  dsimp only at hh
  unfold U V at *
  linarith only [hi,hh,h₁,h₂]

lemma Opt.telescoping (h : Opt A Z X Y) (hm : 1 ≤ m) :
    deviation (X.conv Z) (Y.conv Z) m ≤ deviation (X.conv Z) (Y.conv Z) 1 +
      1000 * ((copies (Z.dif Z) m).H + (copies (Z.dif Z) (m+1)).H - 2*Z.H) := by
  induction m,hm using Nat.le_induction with
  | base =>
    have h₁ := copies_mono (Z.dif Z) (show 1 ≤ 1+1 by decide)
    have h₂ := Z.cost_nonneg Z.opp
    simp only [copies_one] at h₁ ⊢
    change 0 ≤ (Z.dif Z).H - Z.H at h₂
    linarith
  | succ m _ ih => linarith only [ih,h.incr m]

lemma change_mono (X Y : Law G) : Monotone (change X Y) := by
  intro i j h
  exact sub_le_sub (add_le_add (copies_mono X h) (copies_mono Y h)) le_rfl

lemma change_left (X Y : Law G) (hm : 1 ≤ m) : (copies X m).H - X.H ≤ change X Y m := by
  have h := copies_mono Y hm
  simp only [change,sumH,copies_one] at h ⊢
  linarith

lemma doubling (X Y : Law G) (m : ℕ) :
    change X Y (2*m) - change X Y m ≤ 8 * (copies X m).rd (copies Y m) := by
  let P := copies X m
  let Q := copies Y m
  have hx : P.cost P ≤ 4 * P.rd Q := by
    have h₁ := P.rd_triangle Q P
    rw [Law.rd_swap Q P] at h₁
    linarith only [h₁,double_self P]
  have hy : Q.cost Q ≤ 4 * P.rd Q := by
    have h₁ := Q.rd_triangle P Q
    rw [Law.rd_swap Q P] at h₁
    linarith only [h₁,double_self Q]
  simp only [P,Q,Law.cost] at hx hy
  simp only [change,sumH,two_mul,copies_add]
  linarith only [hx,hy]

#print axioms Opt.telescoping
end Fresh
end Cyclic.Orders.NearFour.Exact
end
