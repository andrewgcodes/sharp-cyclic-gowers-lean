import OrdersTripletPrefixSpace

/-! Use the additional rank parameter only on the
private lists of the comparison. Both old and new lists fit
cubic rank if the original rank times the parameter does. -/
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

section
def account (A C : ℕ) := C*(1+A+1)
def rate (A C L J H : ℕ) := A+account A C+L+J+H+15

lemma small (hn : 2 ≤ n) (ht : 2 ≤ t) (ht' : t ≤ n)
    (hd : d*t ≤ A*n^3) (C : ℕ) :
    d ≤ A*n^3 ∧ C*(1+d+n^2)*t ≤ account A C*n^3 ∧
    C*(1+d+n^2) ≤ account A C*n^3 := by
  have h₀ : n^2*t ≤ n^3 := (Nat.mul_le_mul_left (n^2) ht').trans_eq (by ring)
  have h₁ : t ≤ n^3 := ht'.trans (by simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)))
  have h₂ : C*(1+d+n^2)*t ≤ account A C*n^3 := by
    unfold account
    rw [mul_assoc,mul_assoc C (1+A+1)]
    apply Nat.mul_le_mul_left
    simp only [add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add h₁ hd) h₀
  exact ⟨(Nat.le_mul_of_pos_right d (by omega)).trans hd,h₂,
    (Nat.le_mul_of_pos_right _ (by omega : 0 < t)).trans h₂⟩

lemma rank (hn : 2 ≤ n) (ht : 2 ≤ t) (ht' : t ≤ n) (hd : d*t ≤ A*n^3) (C B : ℕ) :
    B*(1+d+C*(1+d+n^2)*t) ≤ B*(1+A+account A C)*n^3 := by
  obtain ⟨h₁,h₂,_⟩ := small hn ht ht' hd C
  rw [mul_assoc B (1+A+account A C)]
  apply Nat.mul_le_mul_left
  rw [add_mul (1+A),add_mul 1 A,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) h₁) h₂

#print axioms small
#print axioms rank
end

/-! The same comparison constants allow both a
single measured prefix and sums over a list of prefixes. The
requested word length may be chosen after the tag budgets. -/
section
def commonCost (L J H n : ℕ) := price (L*n) n (H*n+J*n)

lemma room (hn : 2 ≤ n) (hL : 2 ≤ L) (A C J H : ℕ) :
    n ≤ commonCost L J H n ∧ commonCost L J H n+5 ≤ rate A C L J H*n ∧
    price (L*n) 0 (H*n+J*n) ≤ commonCost L J H n ∧
    n ≤ price (L*n) 0 (H*n+J*n) ∧ 1 ≤ rate A C L J H := by
  have hx : n ≤ L*n := Nat.le_mul_of_pos_left _ (by omega)
  unfold commonCost rate price
  simp only [add_mul]
  omega

lemma mass (hn : 2 ≤ n) (ht : 2 ≤ t) (ht' : t ≤ n) (hd : d*t ≤ A*n^3)
    (C L J H : ℕ) :
    d ≤ rate A C L J H*n^3 ∧ C*(1+d+n^2) ≤ rate A C L J H*n^3 := by
  obtain ⟨h₁,_,h₂⟩ := small hn ht ht' hd C
  exact ⟨h₁.trans (Nat.mul_le_mul_right _ (by unfold rate;omega)),
    h₂.trans (Nat.mul_le_mul_right _ (by unfold rate;omega))⟩

#print axioms room
#print axioms mass
end

end Cyclic.Orders.Joint.Triplet
end
