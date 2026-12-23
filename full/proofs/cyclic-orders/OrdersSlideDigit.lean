import OrdersSlidePrime

/-! A digit word uses p times the padding label, then one
coefficient below p for each selected label. -/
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

def scaled (i : I) (k : ℕ) := (k:ℤ) • Test.atom i

lemma scaled_cost (i : I) (k : ℕ) : cost (scaled i k) = k := by
  rw [scaled,cost]
  simp only [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,← mul_sum]
  rw [← cost,Test.atom_cost,mul_one]

lemma scaled_read {E : Type} [AddCommGroup E] (g : I → E) (i : I) (k : ℕ) :
    eval g (scaled i k) = (k:ℤ) • g i := by
  rw [← Test.atom_eval g i]
  simp only [scaled,eval,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]

def word (z : W → I) (b : Fin r → I) (x : W × (Fin r → Fin p)) :=
  scaled (z x.1) p + ∑ i, scaled (b i) (x.2 i).val

omit [Fintype W] [Nonempty W] [Fact (Nat.Prime p)] in
theorem digit_cost (z : W → I) (b : Fin r → I) (x : W × (Fin r → Fin p)) :
    cost (word z b x) ≤ (r+1)*p := by
  have hh := Capacity.cost_sum (fun i => scaled (b i) (x.2 i).val)
    (H:=p) (fun i => (scaled_cost _ _).le.trans (x.2 i).isLt.le)
  rw [Fintype.card_fin] at hh
  rw [add_mul,one_mul,add_comm]
  exact (Test.cost_add _ _).trans (Nat.add_le_add (scaled_cost _ _).le hh)

omit [Fintype W] [Nonempty W] [Fact (Nat.Prime p)] in
theorem digit_read {E : Type} [AddCommGroup E] (g : I → E)
    (z : W → I) (b : Fin r → I) (x : W × (Fin r → Fin p)) :
    eval g (word z b x) = (p:ℤ) • g (z x.1) + ∑ i, ((x.2 i).val:ℤ) • g (b i) := by
  have h (a b : I → ℤ) : eval g (a+b) = eval g a + eval g b := by
    simp only [eval,Pi.add_apply,add_smul,sum_add_distrib]
  rw [word,h,Capacity.eval_sum]
  simp only [scaled_read]

#print axioms digit_cost
#print axioms digit_read
end Cyclic.Orders.Joint.Slide
end
