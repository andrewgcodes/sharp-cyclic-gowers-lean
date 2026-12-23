import OrdersTestSelection

/-! A finite sampler puts positive mass on every prescribed
label and on every padding label. Use the same Fourier estimate
for both parts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)
variable [Nonempty W] [NeZero n]

abbrev Sample (W : Type) (n : ℕ) := Bool × W × Fin n

def mixed (z : W → I) (a : Fin n → I) (s : Sample W n) :=
  if s.1 then z s.2.1 else a s.2.2

lemma sample (z : W → I) (a : Fin n → I) (P : I → Prop) :
    pr (fun s => P (mixed z a s)) =
      (pr (fun x => P (z x)) + pr (fun i => P (a i)))/2 := by
  rw [Cube.pr_num,Cube.pr_num,Cube.pr_num,Counting.size,Counting.size,Counting.size]
  simp only [Counting.num_sum,mixed,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Bool.false_eq_true,if_false,if_true,
    sum_const,card_univ,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_mul,← mul_sum]
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos n)
  field_simp

theorem select (z : W → I) (a : Fin n → I) (P : I → Prop)
    (h : 8*(n:ℝ)*pr (fun s => P (mixed z a s)) ≤ 1) :
    (∀ i, ¬P (a i)) ∧ 4*(n:ℝ)*pr (fun x => P (z x)) ≤ 1 := by
  rw [sample] at h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := mul_nonneg hn.le (Cube.pr_range (fun x => P (z x))).1
  have h₂ := mul_nonneg hn.le (Cube.pr_range (fun i => P (a i))).1
  refine ⟨?_,by linarith only [h,h₂]⟩
  intro i hi
  have hm : 1 ≤ (n:ℝ)*pr (fun i => P (a i)) := by
    rw [Cube.pr_num,Counting.size,Fintype.card_fin,mul_div_cancel₀ _ hn.ne',
      Counting.num]
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  linarith only [h,h₁,hm]

#print axioms select
end Cyclic.Orders.Joint.Test
end
