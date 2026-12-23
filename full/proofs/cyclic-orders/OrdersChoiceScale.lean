import OrdersOrientedFreeze

/-! The polynomial word costs and the horizon for drift relations
may be chosen after the chart parameters. They enter the seed
length but never change the number of samples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)
open Menu.Plane (width factor)
namespace Scale
variable {b t A G W J H M x : ℕ}


def large (A W : ℕ) := A+W+4

def letters (A W : ℕ) := (W+2*A+2)*A+4

def tags (A W x : ℕ) := large A W*((296+70*x)*large A W)

def codeLength (A W x : ℕ) := 2*Dilation.budget (letters A W) (tags A W x)

def side (A W G : ℕ) := W+3*A+G+10

def cap (A W G x : ℕ) := 18*factor A (side A W G) (codeLength A W x) + G + 10

lemma alphabet (hH : 1 ≤ H) (hM : 1 ≤ M) :
    (W*H + 2*(A*H) + 2)*(A*M)+4 ≤ H*(letters A W*M) := by
  have h₁ : W*H+2*(A*H)+2 ≤ (W+2*A+2)*H := by
    simp only [add_mul,mul_assoc]
    omega
  have h₂ : 4 ≤ 4*(H*M) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hH hM)
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂).trans_eq (by unfold letters; ring)

lemma tag_eq (A W x H M : ℕ) :
    large A W*H*((296+70*x)*(large A W*M)) = H*(tags A W x*M) := by
  unfold tags
  ring

lemma side_ok (A W G : ℕ) (hH : 1 ≤ H) :
    W*H + (A*H+3+2) + G*H + H + H + 3 + 2*(A*H) ≤ side A W G*H := by
  simp only [side,add_mul,mul_assoc]
  omega

lemma cap_pos (A W G x : ℕ) : 1 ≤ cap A W G x := by unfold cap;omega

lemma cost_ok (A W G x : ℕ) (hH : 1 ≤ H) :
    G*H+(8*H+1)+1 ≤ cap A W G x*H := by
  unfold cap
  rw [add_mul,add_mul];omega

lemma allowed (A W G x H : ℕ) :
    18*factor A (side A W G) (codeLength A W x)*H^3 ≤ cap A W G x*H^3 :=
  Nat.mul_le_mul_right _ (by unfold cap;omega)

open Filter in
theorem threshold (A B J b : ℕ) (hb : 1 ≤ b) :
    ∃ N : ℕ, ∀ t ≥ N,
      J*t^(b+1) ≤ 2^(t^b) ∧
      width B (A*t^b) (A*t^b) (A*t^(b+1)) (J*t^(b+1)) + 1 ≤ (2^(t^b))^3 := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2,NearFour.Extract.eventually_small J (b+1),
    NearFour.Extract.eventually_small (factor A B J+1) (b+(b+1))] with t ht h₁ h₂
  have he : t ≤ t^b := by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
  refine ⟨h₁.trans h₃,?_⟩
  have hw := Menu.Plane.width_bound A B J (t^b) (t^(b+1)) (by omega)
    (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← pow_add] at hw
  rw [add_mul,one_mul] at h₂
  have h₄ := Nat.one_le_pow (b+(b+1)) t (by omega)
  refine le_trans ?_
    (h₃.trans (by simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^(t^b) by positivity) (show 1 ≤ 3 by decide)))
  omega

#print axioms threshold
end Scale
end Cyclic.Orders.Joint.Response
end
