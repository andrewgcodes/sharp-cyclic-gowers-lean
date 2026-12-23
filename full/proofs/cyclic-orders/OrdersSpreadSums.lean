import OrdersGainFifth
import OrdersTotalFifth
import OrdersCoefficientsPeel

/-! Absolute counts at a fixed word length suffice when
discarding ordered tags. The same input scale is used for the
original chain and all lower arity slices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



def Cost (n J : ℕ) (A : ℝ → Prop) :=
  ∃ T : Finset ℝ, T.card ≤ 2^J ∧ ∀ x, Packing.Sum A (2^(2*n)) x → x ∈ T

def combine (A B : ℝ → Prop) (x : ℝ) :=
  ∃ y z, A y ∧ B z ∧ x = y+z

def reverse (A : ℝ → Prop) (x : ℝ) := A (-x)

variable {A B : ℝ → Prop}

theorem Cost.mono (h : Cost n J A) (hs : s ≤ n) (hk : J ≤ K) : Cost s K A := by
  obtain ⟨T,hT,hA⟩ := h
  refine ⟨T,hT.trans (Nat.pow_le_pow_right (by decide) hk),?_⟩
  rintro x ⟨r,P,z,hP,hz,he⟩
  exact hA x ⟨r,P,z,hP,hz.trans (Nat.pow_le_pow_right (by decide) (by omega)),he⟩

theorem Cost.neg (h : Cost n J A) : Cost n J (reverse A) := by
  obtain ⟨T,hT,hA⟩ := h
  refine ⟨T.image Neg.neg,card_image_le.trans hT,?_⟩
  rintro x ⟨r,P,z,hP,hz,rfl⟩
  refine mem_image.mpr ⟨_,hA _ ⟨r,fun i => -P i,z,hP,hz,rfl⟩,?_⟩
  simp only [smul_neg,sum_neg_distrib,neg_neg]

theorem Cost.add (h : Cost n J A) (g : Cost n K B) : Cost n (J+K) (combine A B) := by
  obtain ⟨T,hT,hA⟩ := h
  obtain ⟨S,hS,hB⟩ := g
  refine ⟨(T ×ˢ S).image (fun v => v.1+v.2),card_image_le.trans ?_,?_⟩
  · rw [card_product,pow_add]
    exact Nat.mul_le_mul hT hS
  rintro x ⟨r,P,z,hP,hz,rfl⟩
  choose U V hu hv he using hP
  refine mem_image.mpr ⟨(_, _),mem_product.mpr
    ⟨hA _ ⟨r,U,z,hu,hz,rfl⟩,hB _ ⟨r,V,z,hv,hz,rfl⟩⟩,?_⟩
  simp only [he,smul_add,sum_add_distrib]
  rfl

#print axioms Cost.add
#print axioms Cost.neg
end Cyclic.Orders.Joint.Spread
end
