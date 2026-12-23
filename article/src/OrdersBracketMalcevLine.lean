import OrdersDescentMalcev

/-! Restriction to one of the two coordinate axes on the signed grid.
Identify each Newton coefficient with a repeated difference of the
original function, whose weighted degree has dropped accordingly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Finset Period
open scoped Classical
set_option autoImplicit false
variable {d k m : ℕ} {w : Fin d → ℕ} {f : Vec d × Vec d → ℝ}

namespace Grid

abbrev Point (d : ℕ) := Vec d × Vec d
abbrev Index (d : ℕ) := Bool × Fin d

def dir (i : Index d) (t : ℝ) := (i.1,i.2,t)
def moved (w : Fin d → ℕ) (i : Index d) (p : Point d) (t : ℝ) :=
  (axes w).move (dir i t) p

@[simp] lemma moved_zero (i : Index d) (p : Point d) : moved w i p 0 = p := by
  have h : axis i.2 0 = 0 := by ext; simp [axis]
  simp [moved,axes,dir,h]

lemma moved_step (i : Index d) (p : Point d) (t : ℝ) :
    moved w i p (t+1) = moved w i (moved w i p t) 1 := by
  have h : axis i.2 (t+1) = axis i.2 t + axis i.2 1 := by
    ext j
    by_cases hj : j = i.2 <;> simp [axis,hj]
  cases i with
  | mk a j => cases a <;> simp [moved,axes,dir,h,add_assoc]

lemma coeff_int_line {u : ℤ → ℝ} {U : ℝ → ℝ} (he : ∀ n : ℤ, u n = U n) (r : ℕ) :
    integers.diffs u (List.replicate r (1:ℤ)) 0 = coeff U r := by
  induction r generalizing u U with
  | zero => simp [Directions.diffs,coeff,he]
  | succ r ih =>
    rw [List.replicate_succ,Directions.diffs,coeff]
    apply ih
    intro n
    change u (n+1) - u n = U (n+1) - U n
    rw [he,he,Int.cast_add,Int.cast_one]

def derived (w : Fin d → ℕ) (i : Index d) (r : ℕ) (f : Point d → ℝ) :=
  (axes w).diffs f (List.replicate r (dir i 1))

lemma line_diffs (i : Index d) (p : Point d) (r : ℕ) (n : ℤ) :
    integers.diffs (fun t : ℤ => f (moved w i p t)) (List.replicate r (1:ℤ)) n =
      derived w i r f (moved w i p n) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    have h :
        integers.diff 1 (fun t : ℤ => f (moved w i p t)) =
          fun t : ℤ => (axes w).diff (dir i 1) f (moved w i p t) := by
      funext t
      change f (moved w i p ((t+1 : ℤ):ℝ)) - f (moved w i p t) =
        f (moved w i (moved w i p t) 1) - f (moved w i p t)
      rw [Int.cast_add,Int.cast_one,moved_step]
    rw [List.replicate_succ,Directions.diffs,h,ih]
    unfold derived
    rw [List.replicate_succ,Directions.diffs]

lemma repeat_cost (w : Fin d → ℕ) (i : Index d) (r : ℕ) :
    (axes w).cost (List.replicate r (dir i 1)) = r * w i.2 := by
  simp [Directions.cost,axes,dir,List.map_replicate,List.sum_replicate]

lemma append_diff {X I : Type} (T : Directions X I) (l m : List I) (u : X → ℝ) :
    T.diffs u (l ++ m) = T.diffs (T.diffs u l) m := by
  induction l generalizing u with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,Directions.diffs,Directions.diffs,ih]

lemma derived_degree (hp : (axes w).Degree k f) (i : Index d) (r : ℕ) :
    (axes w).Degree (k - r * w i.2) (derived w i r f) := by
  intro l hl x
  unfold derived
  rw [← append_diff]
  apply hp
  have hc : (axes w).cost (List.replicate r (dir i 1) ++ l) =
      (axes w).cost (List.replicate r (dir i 1)) + (axes w).cost l := by
    simp only [Directions.cost,List.map_append,List.sum_append]
  rw [hc,repeat_cost]
  omega

lemma derived_zero (hp : (axes w).Degree k f) (i : Index d) (r : ℕ)
    (hr : k < r*w i.2) (x : Point d) : derived w i r f x = 0 :=
  hp _ (by rwa [repeat_cost]) x

theorem on_line (hw : ∀ i, 1 ≤ w i) (hp : (axes w).Degree k f)
    (i : Index d) (p : Point d) (n : ℤ) :
    f (moved w i p n) =
      ∑ r : Fin (k+1), derived w i r.val f p * bin r.val n := by
  let u := fun t : ℤ => f (moved w i p t)
  have h (x : ℤ) : integers.diffs u (List.replicate (k+1) (1 : ℤ)) x = 0 := by
    unfold u
    rw [line_diffs]
    exact derived_zero hp i _ (lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_mul_of_pos_right _ (hw i.2))) _
  obtain ⟨a,ha⟩ := unit_expansion h
  have hcoeff (r : Fin (k+1)) : a r = derived w i r.val f p := by
    rw [← curve_coeff a r,← coeff_int_line ha]
    unfold u
    rw [line_diffs,Int.cast_zero,moved_zero]
  change u n = _
  rw [ha,curve]
  simp only [hcoeff]

#print axioms derived_degree
#print axioms on_line
end Grid
end Cyclic.Orders.Nil.Malcev
end
