import OrdersMeetTest

/-! Use every selected anchor word at all required
multiples. The two words keep their separate endpoint constraints. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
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



variable {X Y : Type} {f : ZMod p → X} {g : ZMod p → Y} {T : ZMod p → Fin r → ℤ}

theorem add_words (a : Fin m → Fin r → ℤ)
    (ha : ∀ i, WordSplit k T f g (a i)) (hm : m ≤ 2^n) :
    WordSplit (n+k) T f g (∑ i, a i) := by
  choose u v hu hv h₁ h₂ he using ha
  refine ⟨∑ i, u i,∑ i, v i,Formal.Valid.sum (fun i _ => hu i),
    Formal.Valid.sum (fun i _ => hv i),?_,?_,?_⟩
  · apply (Formal.length_sum ..).trans
    apply (sum_le_sum (fun i _ => h₁ i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hm
  · apply (Formal.length_sum ..).trans
    apply (sum_le_sum (fun i _ => h₂ i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hm
  rw [Formal.eval_sum,Formal.eval_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => he i)

theorem scale_word {x : Fin r → ℤ} (h : WordSplit k T f g x) (hm : m ≤ 2^n) :
    WordSplit (n+k) (lift T) f g (m • realZ x) := by
  obtain ⟨u,v,hu,hv,hl,hr,he⟩ := h
  refine ⟨m • u,m • v,hu.nsmul m,hv.nsmul m,?_,?_,?_⟩
  · rw [Formal.length_nsmul,pow_add]
    exact Nat.mul_le_mul hm hl
  · rw [Formal.length_nsmul,pow_add]
    exact Nat.mul_le_mul hm hr
  rw [Formal.eval_nsmul,Formal.eval_nsmul,evaluate,evaluate,← smul_add,← map_add,he]

#print axioms add_words
#print axioms scale_word
end Cyclic.Orders.Joint.Meet
end
