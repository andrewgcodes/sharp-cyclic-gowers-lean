import OrdersSlideDigit

/-! Modulo p, padding disappears. Independence separates
the digit choices without requiring a bound on the entries. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {p r u : ℕ} [Fact (Nat.Prime p)]

omit [Fintype W] [Nonempty W] in
lemma reduce_word (c : I → Z u) (z : W → I) (b : Fin r → I)
    (x : W × (Fin r → Fin p)) :
    reduce p (eval c (word z b x)) =
      Fintype.linearCombination (ZMod p) (fun i => reduce p (c (b i)))
        (fun i => ((x.2 i).val:ZMod p)) := by
  rw [digit_read,Fintype.linearCombination_apply,map_add,map_sum]
  simp only [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod p),Int.cast_natCast,
    ZMod.natCast_self,zero_smul,zero_add]

omit [Fintype W] [Nonempty W] in
theorem digits {c : I → Z u} {z : W → I} {b : Fin r → I}
    (hi : LinearIndependent (ZMod p) (fun i => reduce p (c (b i))))
    {x y : W × (Fin r → Fin p)} (h : eval c (word z b x) = eval c (word z b y)) :
    x.2 = y.2 := by
  have he := congrArg (reduce p) h
  rw [reduce_word,reduce_word] at he
  have hc := hi.fintypeLinearCombination_injective he
  funext i
  have ht := congrArg ZMod.val (congrFun hc i)
  rw [ZMod.val_cast_of_lt (x.2 i).isLt,ZMod.val_cast_of_lt (y.2 i).isLt] at ht
  exact Fin.ext ht

#print axioms digits
end Cyclic.Orders.Joint.Slide
end
