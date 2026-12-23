import OrdersDescentNPJoint

/-! Real arithmetic with explicit budgets. Constants in the readouts
are unrestricted, so arbitrary scalar combinations pay only for the
underlying list of orbits. -/
noncomputable section
namespace Cyclic.Orders.Agreement.NP
open Nil Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {H ι : Type} [AddCommGroup H] {e j L M : ℕ} {f g : H → ℝ}

theorem add (hf : NP e L f) (hg : NP e M g) : NP e (L+M) (fun x => f x + g x) := by
  obtain ⟨d,hd,G,hs,hc,u,hu,hb,F,P,hF,hP,hf',hg'⟩ := hf.pair hg le_rfl le_rfl
  exact ⟨d,hd,G,hs,hc,u,hu,hb,_,hF.add hP,fun x => congrArg₂ (· + ·) (hf' x) (hg' x)⟩

theorem sub (hf : NP e L f) (hg : NP e M g) : NP e (L+M) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : NP e L f) (hg : NP j M g) : NP (e+j) (L+M) (fun x => f x * g x) := by
  obtain ⟨d,hd,G,hs,hc,u,hu,hb,F,P,hF,hP,hf',hg'⟩ :=
    hf.pair hg (Nat.le_add_right e j) (Nat.le_add_left j e)
  exact ⟨d,hd,G,hs,hc,u,hu,hb,_,hF.mul hP,fun x => congrArg₂ (· * ·) (hf' x) (hg' x)⟩

theorem smul (hf : NP e L f) (a : ℝ) : NP e L (a • f) := hf.scale a

theorem qsmul (hf : NP e L f) (a : ℚ) : NP e L (a • f) := by
  simpa only [Rat.cast_smul_eq_qsmul ℝ] using (hf.smul (a:ℝ))

theorem zsmul (hf : NP e L f) (a : ℤ) : NP e L (a • f) := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact hf.smul _

theorem sum_finset {F : ι → H → ℝ} (S : Finset ι) (hF : ∀ i ∈ S, NP e L (F i)) :
    NP e (S.card * L) (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty,card_empty,zero_mul] using const H e 0 0
  | @insert i S hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    rw [Nat.add_comm]
    exact (hF i (mem_insert_self _ _)).add (ih (fun j hj => hF _ (mem_insert_of_mem hj)))

theorem sum [Fintype ι] {F : ι → H → ℝ} (hF : ∀ i, NP e L (F i)) :
    NP e (Fintype.card ι * L) (fun x => ∑ i, F i x) := by
  simpa only [card_univ] using sum_finset univ (fun i _ => hF i)

theorem sum_le [Fintype ι] {F : ι → H → ℝ} (hr : Fintype.card ι ≤ L)
    (hF : ∀ i, NP e L (F i)) : NP e (L^2) (fun x => ∑ i, F i x) :=
  (sum hF).mono (by rw [sq]; exact Nat.mul_le_mul_right _ hr)

theorem sum_fun [Fintype ι] {F : ι → H → ℝ} (hF : ∀ i, NP e L (F i)) :
    NP e (Fintype.card ι * L) (∑ i, F i) := by
  simpa only [← Finset.sum_apply,show (fun x => (∑ i, F i) x) = ∑ i, F i from rfl] using sum hF

theorem combination [Fintype ι] {F : ι → H → ℝ} (hF : ∀ i, NP e L (F i)) (c : ι → ℝ) :
    NP e (Fintype.card ι * L) (fun x => ∑ i, c i * F i x) :=
  sum (F := fun i x => c i * F i x) (fun i => (hF i).scale _)

theorem qcombination [Fintype ι] {F : ι → H → ℝ} (hF : ∀ i, NP e L (F i)) (c : ι → ℚ) :
    NP e (Fintype.card ι * L) (∑ i, c i • F i) := sum_fun (fun i => (hF i).qsmul _)

theorem integer_mul (hf : NP e L f) (hM : 1 ≤ M) (z : H → ℤ)
    (hz : ∀ x, |z x| ≤ (2:ℤ)^M) : NP (e+1) (L+M) (fun x => (z x : ℝ) * f x) := by
  simpa only [mul_comm (f _)] using hf.mul (integer hM z hz)

#print axioms add
#print axioms sub
#print axioms mul
#print axioms sum_le
#print axioms qcombination
#print axioms integer_mul
end Cyclic.Orders.Agreement.NP
end
