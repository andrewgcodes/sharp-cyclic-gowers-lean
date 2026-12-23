import OrdersMalcevDefs

/-! Iterated differences commute with one-parameter subgroups and
with scalar coordinates that are additive on a subgroup containing
the entire range of the function. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Directions
set_option autoImplicit false
variable {H X I : Type} [Group H] {d : ℕ} {T : Directions X I} {P : Frame d H}
  {f : X → H} {a : X → ℝ} {i : Fin d}

lemma iter_axis (T : Directions X I) (P : Frame d H) (i : Fin d)
    (a : X → ℝ) (l : List I) (x : X) :
    T.iter (fun y => P.axis i (Multiplicative.ofAdd (a y))) l x =
      P.axis i (Multiplicative.ofAdd (T.diffs a l x)) := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih =>
    rw [iter,diffs,← ih]
    have e : T.shift u (fun y => P.axis i (Multiplicative.ofAdd (a y))) =
        fun y => P.axis i (Multiplicative.ofAdd (T.diff u a y)) := by
      funext y
      rw [shift,diff,sub_eq_add_neg,← map_inv,← map_mul]
      rfl
    rw [e]

lemma diffs_on_subgroup (T : Directions X I) (S : Subgroup H) (u : H → ℝ)
    (hu : ∀ {x y : H}, x ∈ S → y ∈ S → u (x*y) = u x + u y)
    (hf : ∀ x, f x ∈ S) (l : List I) (x : X) :
    T.diffs (fun y => u (f y)) l x = u (T.iter f l x) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have hs (y) : T.shift v f y ∈ S := S.mul_mem (hf _) (S.inv_mem (hf y))
    have he : T.diff v (fun y => u (f y)) = fun y => u (T.shift v f y) := by
      funext y
      have hh := hu (hs y) (hf y)
      rw [shift,mul_assoc,inv_mul_cancel,mul_one] at hh
      exact sub_eq_of_eq_add hh
    rw [diffs,iter,he]
    exact ih hs

#print axioms iter_axis
#print axioms diffs_on_subgroup
end Cyclic.Orders.Nil.Malcev.Directions
end
