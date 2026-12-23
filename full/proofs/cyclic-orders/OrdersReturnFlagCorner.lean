import OrdersReturnFlagFace

/-! Remove all factors missing a step, retaining the all-ones corner.
The base of the character test is averaged, so none of the external
parameters has been chosen in this inequality. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Removal
variable {p r m : ℕ}

def phaseDiff (P : X p r → ℂ) (s h : X p r) :=
  ∏ w : Word r, twist (r-w.card) (P (masked s h w))

lemma final_cube (f : ZMod p → ℂ) (P : X p r → ℂ) (s h : X p r) (x : ZMod p) :
    (∏ w : Word r, twist (r-w.card)
      (f (upper ((s,x) + ∑ i ∈ w, axis i (h i))) *
       P (((s,x) + ∑ i ∈ w, axis i (h i))).1)) =
    der f h (x + ∑ i, s i) * phaseDiff P s h := by
  simp only [shifted,upper_shift,twist_mul,prod_mul_distrib,der,corner,phaseDiff]

variable [NeZero p]
theorem remove (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (hf : ∀ w, Bdd (F w))
    (P : X p r → ℂ) (u : Fin r → X p r → ℂ)
    (hu : ∀ i, Bdd (u i)) (he : ∀ i h a, u i (Function.update h i a) = u i h) :
    ‖𝔼 h, 𝔼 x, corner F h x * (P h * ∏ i, u i h)‖ ^ (2^r) ≤
       𝔼 s, (𝔼 h, avg (F univ) h * phaseDiff P s h).re := by
  let f := fun z : Space p r => F univ (upper z) * P z.1
  have h₀ : (𝔼 h, 𝔼 x, corner F h x * (P h * ∏ i, u i h)) =
      𝔼 z : Space p r, f z * ∏ i, block hr F u i z := by
    rw [expect_prod]
    exact expect_congr rfl fun h _ => expect_congr rfl fun x _ => factorize hr F u P (h,x)
  rw [h₀]
  apply (forward hr axis f (block hr F u) (block_bound hr F hf u hu)
    (block_invariant hr F u he)).trans_eq
  rw [← Complex.re_expect]
  apply congrArg Complex.re
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_prod]
  refine expect_congr rfl fun s _ => ?_
  simp only [f,final_cube,← expect_mul,avg]
  rw [show (𝔼 x, der (F univ) h (x + ∑ i, s i)) = 𝔼 x, der (F univ) h x from
    Fintype.expect_equiv (Equiv.addRight (∑ i, s i)) _ _ (fun _ => rfl)]

lemma proper_chi (b : Fin r → ZMod p) (t : ZMod p) :
    chi (-(∑ i, b i)) t = ∏ i, chi (-(b i)) t := by
  rw [← sum_neg_distrib]
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp [chi]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,← ih]
    simp only [chi,add_mul,AddChar.map_add_eq_mul]

end Removal

theorem remove_corner {p r : ℕ} [NeZero p] (hr : 1 ≤ r)
    (F : Word r → ZMod p → ℂ) (hf : ∀ w, Bdd (F w))
    (b : Fin r → X p r → ZMod p) (hb : ∀ i h a, b i (Function.update h i a) = b i h)
    (t : ZMod p) :
    ‖𝔼 h, 𝔼 x, corner F h x * chi (-(∑ i, b i h)) t‖ ^ (2^r) ≤ (𝔼 h : X p r, avg (F univ) h).re := by
  have h := Removal.remove hr F hf (fun _ => 1) (fun i h => chi (-(b i h)) t)
    (fun _ _ => (norm_chi _ _).le) (fun i h a => by rw [hb])
  simpa only [Removal.proper_chi,one_mul,Removal.phaseDiff,twist_one,prod_const_one,
    mul_one,Fintype.expect_const] using h

#print axioms Removal.remove
#print axioms remove_corner
end Cyclic.Orders.Flag
end
