import OrdersDenomLowerDefs

/-! Translation in one block uses the identity plus a linear shear.
The finite product over all blocks gives a representation of the
translation group, including integral evaluation on the lattice. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

theorem factor_add (b c : Vec (m*r)) (i : Fin m) (β α : Option (Fin r)) :
    factor (b+c) i β α =
      ∑ j : Option (Fin r), factor b i j α * factor c i β j := by
  rw [Fintype.sum_option]
  cases β with
  | none =>
    cases α with
    | none => simp [factor]
    | some l => simp [factor,ite_mul]
  | some k =>
    cases α with
    | none => simp [factor]
    | some l => simp [factor,mul_ite]

theorem entry_add (b c : Vec (m*r)) (β α : Label m r) :
    entry (b+c) β α = ∑ γ, entry b γ α * entry c β γ := by
  unfold entry
  simp_rw [factor_add b c,← prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ => Option (Fin r))
    fun i j => factor b i j (α i) * factor c i (β i) j

@[simp] lemma factor_same (b : Vec (m*r)) (i : Fin m) (a : Option (Fin r)) :
    factor b i a a = 1 := by cases a <;> simp [factor]

@[simp] lemma entry_same (b : Vec (m*r)) (α : Label m r) : entry b α α = 1 := by simp [entry]

theorem entry_zero (β α : Label m r) : entry 0 β α = if α = β then 1 else 0 := by
  split
  next h => rw [h,entry_same]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hβ : β i <;> cases hα : α i <;> simp_all [factor]

@[simp] theorem shift_zero (P : Coeff m r) : shift P 0 = P := by
  funext β
  simp [shift,entry_zero,mul_ite]

@[simp] theorem zero_shift (b : Vec (m*r)) : shift (0 : Coeff m r) b = 0 := by
  funext β
  simp [shift]

theorem add_shift (P Q : Coeff m r) (b : Vec (m*r)) :
    shift (P+Q) b = shift P b + shift Q b := by
  funext β
  simp [shift,add_mul,sum_add_distrib]

theorem shift_shift (P : Coeff m r) (b c : Vec (m*r)) :
    shift (shift P b) c = shift P (b+c) := by
  funext β
  simp only [shift,entry_add,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem op_assoc (g h l : Elt m r) : op (op g h) l = op g (op h l) := by
  apply Elt.ext
  · exact add_assoc _ _ _
  · simp only [op,add_shift,shift_shift,add_assoc]

theorem eval_add (P Q : Coeff m r) (x : Vec (m*r)) :
    eval (P+Q) x = eval P x + eval Q x := by
  rw [eval,eval,eval,add_shift,Pi.add_apply]

theorem eval_shift (P : Coeff m r) (b x : Vec (m*r)) :
    eval (shift P b) x = eval P (x+b) := by
  rw [eval,eval,shift_shift,add_comm]

theorem eval_op (g h : Elt m r) (x : Vec (m*r)) :
    eval (op g h).c x = eval g.c (x+h.a) + eval h.c x := by
  simp only [op,eval_add,eval_shift]

@[simp] theorem eval_zero (P : Coeff m r) : eval P 0 = P (botLabel m r) := by rw [eval,shift_zero]

lemma factor_integral {x : Vec (m*r)} (hx : integral x) (i : Fin m) (β α : Option (Fin r)) :
    ∃ z : ℤ, factor x i β α = (z:ℝ) := by
  cases β with
  | none =>
    cases α with
    | none => exact ⟨1,by simp [factor]⟩
    | some j => exact hx (idx i j)
  | some j => exact ⟨if α = some j then 1 else 0,by simp [factor]⟩

lemma entry_integral {x : Vec (m*r)} (hx : integral x) (β α : Label m r) :
    ∃ z : ℤ, entry x β α = (z:ℝ) := by
  choose z hz using fun i => factor_integral hx i (β i) (α i)
  exact ⟨∏ i, z i,by simp only [entry,hz,Int.cast_prod]⟩

theorem shift_integral {P : Coeff m r} {x : Vec (m*r)} (hp : ∀ α, ∃ z : ℤ, P α = (z:ℝ))
    (hx : integral x) (β : Label m r) : ∃ n : ℤ, shift P x β = (n:ℝ) := by
  choose a ha using hp
  choose b hb using entry_integral hx β
  exact ⟨∑ α, a α * b α,by simp only [shift,ha,hb,Int.cast_sum,Int.cast_mul]⟩

theorem eval_integral {P : Coeff m r} {x : Vec (m*r)} (hp : ∀ α, ∃ z : ℤ, P α = (z:ℝ))
    (hx : integral x) : ∃ n : ℤ, eval P x = (n:ℝ) :=
  shift_integral hp hx _

theorem op_integral {g h : Elt m r} (hg : Integral g) (hh : Integral h) :
    Integral (op g h) := by
  constructor
  · intro i
    obtain ⟨a,ha⟩ := hg.1 i
    obtain ⟨b,hb⟩ := hh.1 i
    exact ⟨a+b,by simp [op,ha,hb]⟩
  intro β
  obtain ⟨a,ha⟩ := shift_integral hg.2 hh.1 β
  obtain ⟨b,hb⟩ := hh.2 β
  exact ⟨a+b,by simp [op,ha,hb]⟩

#print axioms op_assoc
#print axioms eval_op
#print axioms eval_integral
end Cyclic.Orders.Nil.Lower
end
