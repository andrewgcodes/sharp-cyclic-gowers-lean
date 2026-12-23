import OrdersScaledSourceChosen
import OrdersRectNearFourSix

/-! Remove exactly the bounded tag from a scaled row.
Keeping the error inside the new row makes its evaluations
agree exactly on tag-matching words. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open NearFour.Anchor (read read_apply)
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {φ : ZMod p → G} {w : Formal (ZMod p)}

section
def Fit.raw (g : Fit π cover φ n m) (D : ℕ) :=
  D • φ - (D/g.q) • (g.T ∘ g.u)

lemma Fit.untag (g : Fit π cover φ n m) (D : ℕ) (ht : w.Valid g.u) :
    w.eval (g.raw D) = D • w.eval φ := by
  have hh : w.eval (g.T ∘ g.u) = 0 := ht.eval_eq_zero _ (fun _ _ e => congrArg g.T e)
  rw [Fit.raw,Formal.eval_sub_fun,eval_mul,eval_mul,hh,smul_zero,sub_zero]

lemma Fit.raw_word (g : Fit π cover φ n m) (hd : g.q ∣ D) (hD : D ≤ 2^a)
    (hw : w.length ≤ 2^l) (hh : w.eval id = 0) :
    NearBox π (2^(a+(l+(m+1)))) g.box (a+(l+n+1)) (w.eval (g.raw D)) := by
  let f := fun x => cover (g.L (g.Y x))
  let t := g.T ∘ g.u
  let c := D/g.q
  have hc : c ≤ 2^a := (Nat.div_le_self ..).trans hD
  have he : c*g.q = D := Nat.div_mul_cancel hd
  have h₀ (x) : Close π (2^m) ((g.q • φ - f - t) x) := g.ok x
  have h₁ := word_error h₀ hw
  rw [Formal.eval_sub_fun,Formal.eval_sub_fun,eval_mul] at h₁
  have h₂ := scale_box (integral g.lift hw hh g.L cover) hc
  refine ⟨c • w.eval f,h₂,?_⟩
  have h₃ := (h₁.nsmul c).mono (mul_le_mul_of_nonneg_right
    (show (c:ℝ) ≤ 2^a by exact_mod_cast hc) (by positivity))
  rw [smul_sub,smul_sub,← mul_smul,he,sub_right_comm] at h₃
  rw [Fit.raw,Formal.eval_sub_fun,eval_mul,eval_mul,pow_add _ a]
  exact h₃

#print axioms Fit.raw_word
end

/-! Bookkeeping for adding or subtracting words with
separate generator lists. Doubling the error radius suffices
at each step. -/
section
variable {x y : G} {P : Fin d → G} {W : Fin j → G} {H T : ℝ}

lemma NearBox.append (hx : NearBox π H P n x) (hy : NearBox π T W n y) :
    NearBox π (H+T) (Fin.append P W) n (x+y) := by
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hy
  exact ⟨_,ha.append hb,by rw [add_sub_add_comm];exact h₁.add h₂⟩

lemma NearBox.plus (hx : NearBox π (2^m) P n x) (hy : NearBox π (2^m) W n y) :
    NearBox π (2^(m+1)) (Fin.append P W) n (x+y) := by
  rw [pow_succ,mul_two]
  exact hx.append hy

lemma NearBox.pair (hx : NearBox π (2^m) P n x) (hy : NearBox π (2^m) W n y) :
    NearBox π (2^(m+1)) (Fin.append P W) n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.plus hy.neg

lemma NearBox.increase (hx : NearBox π (2^m) P n x) (hle : m ≤ k) :
    NearBox π (2^k) P n x := hx.mono (pow_le_pow_right₀ (by norm_num) hle) le_rfl

#print axioms NearBox.pair
end

end Cyclic.Orders.Joint.ScaledPair
end
