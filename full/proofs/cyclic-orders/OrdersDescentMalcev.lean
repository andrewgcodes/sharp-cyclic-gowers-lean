import OrdersMalcevDefs
import OrdersDenomBalanceMap

/-! Integer forward differences and the degree of a real polynomial.
A primitive in the binomial basis is obtained by prepending the value
at zero. Agreement of first differences gives the identity on both
halves of the integer line. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Period
set_option autoImplicit false

/-- A vanishing difference of order `m` yields a Newton expansion with
`m` coefficients. For `m = 0` this is the empty sum. -/
theorem unit_expansion {m : ℕ} {f : ℤ → ℝ}
    (h : ∀ x, integers.diffs f (List.replicate m (1 : ℤ)) x = 0) :
    ∃ c : Fin m → ℝ, ∀ n : ℤ, f n = curve c n := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun _ => 0,fun n => ?_⟩
    simpa [curve,Directions.diffs] using h n
  | succ m ih =>
    rw [List.replicate_succ,Directions.diffs] at h
    obtain ⟨b,hb⟩ := ih h
    let c : Fin (m+1) → ℝ := Fin.cons (f 0) b
    refine ⟨c,IntegerCurve.by_step ?_ ?_⟩
    · rw [Int.cast_zero,curve,Fin.sum_univ_succ]
      simp [c]
    intro n
    have eq := delta_curve c n
    rw [show Fin.tail c = b from Fin.tail_cons _ _,← hb n] at eq
    rw [Int.cast_add,Int.cast_one]
    exact eq.symm

/-- Testing only repeated increments of one suffices. -/
theorem of_unit {k : ℕ} {f : ℤ → ℝ}
    (h : ∀ x, integers.diffs f (List.replicate (k+1) (1 : ℤ)) x = 0) :
    curveGrading.deg k f := by
  obtain ⟨c,hc⟩ := unit_expansion h
  obtain ⟨p,hp,he⟩ := degree_curve c
  exact ⟨p,hp,fun n => (hc n).trans (he _)⟩

theorem integer_degree {k : ℕ} {f : ℤ → ℝ} (h : integers.Degree k f) :
    curveGrading.deg k f := by
  apply of_unit
  apply h
  simp [Directions.cost,integers,List.map_replicate,List.sum_replicate]

theorem integer_polynomial {k : ℕ} {u : ℤ → ℝ} (h : integers.Degree k u) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ n : ℤ, u n = p.eval (n : ℝ) :=
  integer_degree h

#print axioms unit_expansion
#print axioms of_unit
#print axioms integer_degree
#print axioms integer_polynomial

end Cyclic.Orders.Nil.Malcev
end
