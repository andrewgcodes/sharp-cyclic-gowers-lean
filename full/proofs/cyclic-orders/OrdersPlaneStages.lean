import OrdersPlaneThree

/-! Choose all three density budgets at unit scale. At later
scales the ordinary lift counts are set by the exact arguments
of the two lifting theorems. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}

structure Rates where
  v : ℕ
  P : ℕ
  N : ℕ
  s : ℕ

def rates (u v : ℕ) : Rates :=
  let P := v+2*u+12
  let N := 12307*P+2*u+12
  ⟨v,P,N,2*(12307*N+4*u)+3⟩

def stage (B u v H : ℕ) (hH : 1 ≤ H) : Stage H (u*H) :=
  let R := rates u v
  let i := cost₁ (R.N*H) (u*H) (R.s*H)
  let b₁ := B*(i+1)
  let b₂ := B*(remaining i b₁+1)
  ⟨v*H,R.P*H,R.N*H,R.s*H,b₁,b₂,
    by simp only [R,rates,add_mul,mul_assoc];omega,
    by simp only [R,rates,add_mul,mul_assoc];omega,
    by simp only [R,rates,add_mul,mul_assoc];omega⟩

def unitStage (B u v : ℕ) := stage B u v 1 le_rfl

def nextRate (B u v : ℕ) := (unitStage B u v).output

lemma prior (B u v : ℕ) : v ≤ nextRate B u v := by
  unfold nextRate Stage.output
  have he : (unitStage B u v).v = v := by change v*1=v;simp
  omega

lemma first_size (N u s : ℕ) (hH : 1 ≤ H) :
    cost₁ (N*H) (u*H) (s*H) ≤ cost₁ N u s * H := by
  simp only [cost₁,Joint.Scale.paired,add_mul,mul_assoc]
  omega

lemma pass_size (B u v : ℕ) (hH : 1 ≤ H) :
    let X := stage B u v H hH
    let Y := unitStage B u v
    cost₁ X.N (u*H) X.s ≤ cost₁ Y.N (u*1) Y.s * H ∧
      X.b₁ ≤ Y.b₁*H ∧ X.b₂ ≤ Y.b₂*H := by
  intro X Y
  let R := rates u v
  have hn : Y.N = R.N := Nat.mul_one _
  have hs : Y.s = R.s := Nat.mul_one _
  have h : cost₁ X.N (u*H) X.s ≤ cost₁ Y.N (u*1) Y.s * H := by
    rw [hn,hs,mul_one]
    exact first_size _ _ _ hH
  have h₁ : X.b₁ ≤ Y.b₁*H := by
    change B*(cost₁ X.N (u*H) X.s+1) ≤ B*(cost₁ Y.N (u*1) Y.s+1)*H
    rw [mul_assoc B,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : X.b₂ ≤ Y.b₂*H := by
    change B*(remaining (cost₁ X.N (u*H) X.s) X.b₁+1) ≤
      B*(remaining (cost₁ Y.N (u*1) Y.s) Y.b₁+1)*H
    rw [mul_assoc B]
    apply Nat.mul_le_mul_left
    simp only [remaining,add_mul,one_mul]
    omega
  exact ⟨h,h₁,h₂⟩

lemma next_le (B u v : ℕ) (hH : 1 ≤ H) : (stage B u v H hH).output ≤ nextRate B u v*H := by
  obtain ⟨h,h₁,h₂⟩ := pass_size B u v hH
  have hv : (stage B u v H hH).v = (unitStage B u v).v * H :=
    (congrArg (· * H) (Nat.mul_one v)).symm
  unfold nextRate Stage.output keepBits Joint.Scale.density
  simp only [remaining,add_mul,mul_assoc,one_mul]
  omega

#print axioms next_le
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
