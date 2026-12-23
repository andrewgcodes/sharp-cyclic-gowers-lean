import OrdersNearFourDefs
import GowersGraph
import GowersShift

/-! Real convolution in any subset of the axes. The probability on
each individual direction can be chosen separately. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]


def blur (w : ZMod p → ℝ) (g : (Fin r → ZMod p) → ℂ) (h : Fin r → ZMod p) :=
  𝔼 y : Fin r → ZMod p, ((∏ i, w (y i):ℝ):ℂ) * g (h+y)

namespace BoxSmooth
abbrev Steps (p r : ℕ) := Fin r → ZMod p
abbrev Array (p r : ℕ) := Steps p r → ZMod p → ℝ

def density (w : Fin r → ZMod p → ℝ) (y : Steps p r) := ∏ i, w i (y i)

def select (s : Finset (Fin r)) (y : Steps p r) : Steps p r :=
  fun j => if j ∈ s then y j else 0

def conv (w : Fin r → ZMod p → ℝ) (s : Finset (Fin r)) (m : Array p r) : Array p r :=
  fun h ξ => 𝔼 y, density w y * m (h + select s y) ξ

def rev (w : Fin r → ZMod p → ℝ) (s : Finset (Fin r)) (m : Array p r) : Array p r :=
  fun h ξ => 𝔼 y, density w y * m (h - select s y) ξ

def along (u : ZMod p → ℝ) (i : Fin r) (m : Array p r) : Array p r :=
  fun h ξ => 𝔼 z, u z * m (h + Pi.single i z) ξ

def massSq (P : Finset (ZMod p)) (m : Array p r) :=
  𝔼 h, ∑ ξ ∈ P, (m h ξ)^2

structure Valid (w : Fin r → ZMod p → ℝ) : Prop where
  pos : ∀ i y, 0 ≤ w i y
  mean : ∀ i, (𝔼 y, w i y) = 1

variable {w : Fin r → ZMod p → ℝ} {m : Array p r} (s : Finset (Fin r))

lemma Valid.total (hw : Valid w) : (𝔼 y, density w y) = 1 := by
  apply Complex.ofReal_inj.mp
  simp only [density,Complex.ofReal_expect,Complex.ofReal_prod]
  rw [← product_expect (fun i y => (w i y:ℂ))]
  simp only [← Complex.ofReal_expect,hw.mean,Complex.ofReal_one,prod_const_one]

lemma Valid.nn (hw : Valid w) (y) : 0 ≤ density w y :=
  prod_nonneg (fun i _ => hw.pos i _)

def UnitRange (m : Array p r) := ∀ h ξ, 0 ≤ m h ξ ∧ m h ξ ≤ 1

lemma range (hw : Valid w) (hm : UnitRange m) (a : Steps p r → Steps p r) (ξ) :
    0 ≤ (𝔼 y, density w y * m (a y) ξ) ∧ (𝔼 y, density w y * m (a y) ξ) ≤ 1 := by
  exact ⟨expect_nonneg fun y _ => mul_nonneg (hw.nn y) (hm _ _).1,
    (expect_le_expect fun y _ => mul_le_of_le_one_right (hw.nn y) (hm _ _).2).trans_eq hw.total⟩

lemma unit_range (hw : Valid w) (hm : UnitRange m) :
    UnitRange (rev w s (conv w s m)) :=
  fun h ξ => range hw (fun a i => range hw hm (fun y => a + select s y) i)
    (fun y => h - select s y) ξ

lemma energy (P : Finset (ZMod p)) (w : Fin r → ZMod p → ℝ) (m : Array p r) :
    (𝔼 h, ∑ ξ ∈ P, rev w s (conv w s m) h ξ * m h ξ) = massSq P (conv w s m) := by
  simp only [massSq,rev,expect_mul,expect_sum_comm]
  apply sum_congr rfl
  intro ξ _
  rw [expect_comm]
  have ht (y : Steps p r) :
      (𝔼 h, density w y * conv w s m (h - select s y) ξ * m h ξ) =
      𝔼 h, density w y * conv w s m h ξ * m (h + select s y) ξ := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (select s y)) _ _ fun h => ?_
    simp
  simp_rw [ht]
  rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  conv_rhs => rw [sq]
  simp_rw [mul_right_comm (density w _) (conv w s m h ξ)]
  rw [← expect_mul]
  rfl

#print axioms energy
end BoxSmooth
end Cyclic.Orders.Flag
end
