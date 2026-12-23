import OrdersControlMalcevAxis
import OrdersCoordMalcev

/-! In ordered Mal'cev coordinates, after the earlier factors have
been removed the next scalar coordinate is additive on the whole
remaining layer. Removing its one-parameter subgroup on the left
preserves the later coordinates and all polynomial bounds. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Directions
set_option autoImplicit false
variable {H X I : Type} [Group H] {d : ℕ} {T : Directions X I} {P : Frame d H}
  {f : X → H} {a : X → ℝ} {i : Fin d}

variable {n : ℕ}

lemma Poly.first_coord (h : T.Poly P n f) (i : Fin d)
    (hz : ∀ x j, j < i → P.chart.symm (f x) j = 0)
    (l : List I) (hl : P.w i < n + T.cost l) (x : X) :
    T.diffs (fun y => P.chart.symm (f y) i) l x = 0 := by
  have hs (y : X) : f y ∈ P.layer (P.w i) := by
    have hmem := (P.adapted (P.chart.symm (f y)) (P.w i)).mpr
      (fun j hj => hz y j (lt_of_not_ge fun hji => hj.not_ge (P.sorted hji)))
    rwa [Equiv.apply_symm_apply] at hmem
  have hu := T.diffs_on_subgroup (P.layer (P.w i)) (fun g => P.chart.symm g i)
    (fun hx hy => P.layer_add i hx hy) hs l x
  have hv : P.chart (P.chart.symm (T.iter f l x)) ∈ P.layer (n + T.cost l) := by
    rw [Equiv.apply_symm_apply]
    exact h l x
  exact hu.trans ((P.adapted _ _).mp hv i hl)

lemma Poly.strip_before (h : T.Poly P n f) (r : ℕ) (hr : r ≤ d) :
    ∃ g, T.Poly P n g ∧ (∀ x (j : Fin d), j.val < r → P.chart.symm (g x) j = 0) ∧
      ∀ x (j : Fin d), r ≤ j.val → P.chart.symm (g x) j = P.chart.symm (f x) j := by
  induction r with
  | zero => exact ⟨f,h,fun _ _ hj => (Nat.not_lt_zero _ hj).elim,fun _ _ _ => rfl⟩
  | succ r ih =>
    let i : Fin d := ⟨r,hr⟩
    obtain ⟨g,hg,hzero,hkeep⟩ := ih (by omega)
    have hz : ∀ x j, j < i → P.chart.symm (g x) j = 0 := fun x j hj => hzero x j hj
    refine ⟨_,hg.erase_coord i hz (hg.first_coord i hz),?_,?_⟩
    · intro x j hj
      rw [Equiv.symm_apply_apply]
      by_cases hji : j = i
      · rw [hji,Function.update_self]
      rw [Function.update_of_ne hji]
      exact hzero x j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun e => hji (Fin.ext e)))
    intro x j hj
    have hji : j ≠ i := fun he => (show r < j.val from hj).ne' (congrArg Fin.val he)
    rw [Equiv.symm_apply_apply,Function.update_of_ne hji]
    exact hkeep x j (by omega)

theorem Poly.coord_vanish (h : T.Poly P n f) (i : Fin d) (l : List I)
    (hl : P.w i < n + T.cost l) (x : X) :
    T.diffs (fun y => P.chart.symm (f y) i) l x = 0 := by
  obtain ⟨g,hg,hz,he⟩ := h.strip_before i.val i.isLt.le
  have hh := hg.first_coord i (fun y j hj => hz y j hj) l hl x
  simp only [fun y => he y i le_rfl] at hh
  exact hh

theorem Poly.coord (h : T.Poly P 0 f) (i : Fin d) :
    T.Degree (P.w i) (fun x => P.chart.symm (f x) i) :=
  fun l hl => h.coord_vanish i l (by simpa only [zero_add] using hl)

#print axioms Poly.coord_vanish
#print axioms Poly.coord
#print axioms Degree.axis
end Cyclic.Orders.Nil.Malcev.Directions
end
