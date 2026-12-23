import OrdersMalcevDefs

/-! Ordered products in an external Mal'cev frame. A pair of lists
can be interleaved whenever each crossing pair of factors commutes.
This also applies in a quotient where the crossings become trivial. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open Multiplicative (ofAdd)
set_option autoImplicit false
variable {d : ℕ} {H K : Type} [Group H] [Group K]

private lemma prod_only (f : Fin d → H) (i : Fin d) (h : ∀ j, j ≠ i → f j = 1) :
    (List.ofFn f).prod = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [List.ofFn_succ,List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.prod_eq_one (by
        intro x hx
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
        exact h _ (Fin.succ_ne_zero j)),mul_one]
    | succ i =>
      rw [h _ (Fin.succ_ne_zero i).symm,one_mul]
      exact ih (fun j => f j.succ) i (fun j hj => h _ (mt Fin.succ_inj.mp hj))

private lemma interleave (f g : Fin d → H)
    (h : ∀ i j, j < i → Commute (f i) (g j)) :
    (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i => f i * g i).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc : Commute (List.ofFn fun i : Fin d => f i.succ).prod (g 0) := by
      apply Commute.list_prod_left
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact h i.succ 0 (Fin.succ_pos _)
    have ht := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i j hij => h _ _ (Fin.succ_lt_succ_iff.mpr hij))
    simp only [List.ofFn_succ,List.prod_cons,mul_assoc,hc.left_comm,ht]

variable (P : Frame d H)

@[simp] lemma axis_zero (i : Fin d) : P.axis i (ofAdd (0 : ℝ)) = 1 :=
  map_one (P.axis i)

lemma axis_add (i : Fin d) (s t : ℝ) :
    P.axis i (ofAdd (s+t)) = P.axis i (ofAdd s) * P.axis i (ofAdd t) :=
  map_mul (P.axis i) (ofAdd s) (ofAdd t)

@[simp] theorem zero : P.chart 0 = 1 := by
  rw [← P.ordered]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact P.axis_zero i

theorem single (i : Fin d) (t : ℝ) :
    P.chart (Coord.axis i t) = P.axis i (ofAdd t) := by
  rw [← P.ordered,prod_only _ i,axis_self]
  intro j hj
  simp [Coord.axis,hj]

theorem axis_mem (i : Fin d) (t : ℝ) : P.axis i (ofAdd t) ∈ P.layer (P.w i) := by
  rw [← P.single,P.adapted]
  intro j hj
  exact if_neg (ne_of_apply_ne P.w hj.ne)

theorem chart_mul_of_commute (φ : H →* K) (x y : Vec d)
    (hc : ∀ i j, j < i → Commute (φ (P.axis i (ofAdd (x i)))) (φ (P.axis j (ofAdd (y j))))) :
    φ (P.chart x) * φ (P.chart y) = φ (P.chart (x+y)) := by
  simp only [← P.ordered,map_list_prod,List.map_ofFn,Function.comp_def,
    Pi.add_apply,P.axis_add,map_mul]
  exact interleave _ _ hc

theorem ordered_mul (x y : Vec d) (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    P.op x y = x + y := by
  apply P.chart.injective
  rw [op,Equiv.apply_symm_apply]
  apply P.chart_mul_of_commute (MonoidHom.id H)
  intro i j hji
  by_cases hx : x i = 0
  · rw [hx,P.axis_zero,map_one]
    exact Commute.one_left _
  have hy : y j = 0 := by_contra fun hy => hji.not_ge (h i j hx hy)
  rw [hy,P.axis_zero,map_one]
  exact Commute.one_right _

theorem strip (x : Vec d) (i : Fin d) (h : ∀ j, j < i → x j = 0) :
    (P.axis i (ofAdd (x i)))⁻¹ * P.chart x = P.chart (Function.update x i 0) := by
  have ho : P.op (Coord.axis i (x i)) (Function.update x i 0) = x := by
    rw [P.ordered_mul]
    · ext j
      by_cases hj : j = i <;> simp [Coord.axis,hj]
    intro j k hj hk
    rw [axis_support hj]
    by_contra! hki
    exact hk (by rw [Function.update_of_ne hki.ne,h k hki])
  have he := congrArg P.chart ho
  rw [op,Equiv.apply_symm_apply,P.single] at he
  rw [← he,inv_mul_cancel_left]

#print axioms zero
#print axioms single
#print axioms axis_mem
#print axioms ordered_mul
#print axioms strip
end Cyclic.Orders.Nil.Malcev.Frame
