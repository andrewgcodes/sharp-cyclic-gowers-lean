import OrdersControlMalcevDiff
import OrdersCoordMalcevBasic
import OrdersShortMalcev

/-! Each one-parameter subgroup converts scalar difference bounds
to the corresponding filtered bounds. The cost formulation also
covers a positive initial filtration index. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Directions
set_option autoImplicit false
variable {H X I : Type} [Group H] {d : ℕ} {T : Directions X I} {P : Frame d H}
  {f : X → H} {a : X → ℝ} {i : Fin d}

variable {n : ℕ}

lemma axis_of_vanish (h : ∀ l, P.w i < n + T.cost l → ∀ x, T.diffs a l x = 0) :
    T.Poly P n (fun x => P.axis i (Multiplicative.ofAdd (a x))) := by
  intro l x
  rw [iter_axis]
  rcases le_or_gt (n+T.cost l) (P.w i) with hl|hl
  · exact P.decreasing hl (P.axis_mem _ _)
  rw [h l hl x,P.axis_zero]
  exact Subgroup.one_mem _

theorem Degree.axis (h : T.Degree (P.w i) a) :
    T.Poly P 0 (fun x => P.axis i (Multiplicative.ofAdd (a x))) :=
  axis_of_vanish fun l hl => h l (by simpa only [zero_add] using hl)

lemma Poly.erase_coord (h : T.Poly P n f) (i : Fin d)
    (hl : ∀ x j, j < i → P.chart.symm (f x) j = 0)
    (ha : ∀ l, P.w i < n + T.cost l → ∀ x,
      T.diffs (fun y => P.chart.symm (f y) i) l x = 0) :
    T.Poly P n (fun x => P.chart (Function.update (P.chart.symm (f x)) i 0)) := by
  have hg := axis_of_vanish (T := T) (P := P) (n := n) (i := i)
    (a := fun y => P.chart.symm (f y) i) ha
  convert hg.inv.mul h using 1
  funext x
  rw [← P.strip _ i (hl x),Equiv.apply_symm_apply]
  rfl

#print axioms Degree.axis
#print axioms Poly.erase_coord
end Cyclic.Orders.Nil.Malcev.Directions
end
