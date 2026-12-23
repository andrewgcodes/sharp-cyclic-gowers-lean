import OrdersNetworkNearFourAnchorSplit
import OrdersReturnNearFourMerge

/-! The anchor digits give the extra visible lifts, with trivial
characters. The short directions are read out directly from Y by a
real linear map, so no coordinate-height estimate for those digits
is needed. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

namespace AnchorRead
open PairProof

structure Data (G : GridSplit l j Y) (b : ℕ) (S : Finset (Fin r → ℤ)) where
  s : ℕ
  D : ℕ
  tag : ZMod p → Fin r → ℤ
  z : ZMod p → Fin s → ℤ
  w : Fin s → Fin r → ℤ
  size : s ≤ b
  pos : 1 ≤ D
  bound : D ≤ 2^b
  few : (Cube.values tag).card ≤ 2^b
  small : ∀ x i, (z x i).natAbs ≤ 2^b
  regular : Regular b z
  words : ∀ i, ∃ m ≤ 2^b, ∃ f : Fin m → Fin r → ℤ,
    (∀ t, f t ∈ S-S) ∧ w i = ∑ t, f t
  formula : ∀ x, D • G.T x = D • tag x + ∑ i, z x i • w i

namespace Data
variable {G : GridSplit l j Y} {S : Finset (Fin r → ℤ)} (A : Data G b S)

def digit (x : ZMod p) : Vec A.s := fun i => A.z x i

lemma digit_lifts : Lifts b A.digit := by
  refine ⟨A.size,?_,?_,?_⟩
  · intro x i
    have h : |A.z x i| ≤ (2:ℤ)^b := by rw [Int.abs_eq_natAbs]; exact_mod_cast A.small x i
    unfold digit; exact_mod_cast h
  · intro i
    exact ⟨0,fun x => ⟨A.z x i,by simp [digit]⟩⟩
  · intro _
    let L : (Fin A.s → ℤ) →+ Vec A.s :=
      AddMonoidHom.mk' (fun x i => (x i:ℝ)) (fun x y => by ext; simp)
    exact A.regular.map L

def Z (x : ZMod p) : Vec (r + A.s) := Fin.append (Y x) (A.digit x)
def M : Fin (r+A.s) → ℕ :=
  Fin.append (fun i => 2*A.D*G.M i) (fun _ : Fin A.s => 2^(b+1))
def v (q : ℕ) : Fin (r+A.s) → Vec r :=
  Fin.append (fun i => q • G.β i) (fun i => q • G.U (A.w i))
def coeff (x y : ZMod p) : Fin (r+A.s) → ℤ :=
  Fin.append (fun i => (A.D:ℤ) * (G.δ x i-G.δ y i)) (fun i => A.z x i - A.z y i)

def B : Vec (r+A.s) →ₗ[ℝ] Vec (r+A.s) :=
  LinearMap.pi (Fin.append
    (fun i : Fin r => (A.D:ℝ) • ((LinearMap.proj i).comp (G.ℓ.comp (front r A.s))))
    (fun i : Fin A.s => (LinearMap.proj i).comp (back r A.s)))

lemma width_pos (i) : 1 ≤ A.M i := by
  cases i using Fin.addCases with
  | left i =>
    rw [M,Fin.append_left]
    exact Nat.mul_pos (Nat.mul_pos (by decide) A.pos) (G.pos i)
  | right i => rw [M,Fin.append_right];exact Nat.one_le_two_pow

lemma short_le (x i) : (G.δ x i).natAbs ≤ G.M i := by
  have h := G.short x i
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

lemma coeff_le (x y i) : (A.coeff x y i).natAbs ≤ A.M i := by
  cases i using Fin.addCases with
  | left i =>
    rw [coeff,Fin.append_left,M,Fin.append_left,Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.mul_le_mul_left _ ((Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (short_le (G:=G) x i) (short_le (G:=G) y i)))).trans_eq
    ring
  | right i =>
    rw [coeff,Fin.append_right,M,Fin.append_right,pow_succ,mul_two]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (A.small x i) (A.small y i))

lemma coeff_linear (x y i) : (A.coeff x y i:ℝ) = A.B (A.Z x - A.Z y) i := by
  cases i using Fin.addCases <;>
    simp [B,coeff,Z,LinearMap.pi_apply,G.lin,digit]

#print axioms digit_lifts
#print axioms coeff_linear
end Data
end AnchorRead

end Cyclic.Orders.NearFour
end
