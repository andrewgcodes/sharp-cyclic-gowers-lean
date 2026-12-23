import OrdersBracketMalcevLine

/-! Successively turn on the coordinates from either block of the
input. A difference of order r in direction i costs exactly r*w(i)
in the polynomial that reconstructs the next coordinate. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Finset Period
open scoped Classical
set_option autoImplicit false
variable {d k m : ℕ} {w : Fin d → ℕ} {f : Vec d × Vec d → ℝ}

namespace Grid

def atGrid (f : Point d → ℝ) :=
  ∀ x y, integral x → integral y → ∃ n : ℤ, f (x,y) = n

lemma integral_step {x : Vec d} (hx : integral x) (i : Fin d) :
    integral (x + axis i 1) := by
  intro j
  obtain ⟨z,hz⟩ := hx j
  by_cases hji : j = i
  · exact ⟨z+1,by subst j; simp [axis,hz]⟩
  exact ⟨z,by simp [axis,hji,hz]⟩

lemma atGrid.diff (h : atGrid f) (w : Fin d → ℕ) (i : Index d) :
    atGrid ((axes w).diff (dir i 1) f) := by
  intro x y hx hy
  obtain ⟨z,hz⟩ := h x y hx hy
  have ht : ∃ t : ℤ, f ((axes w).move (dir i 1) (x,y)) = t := by
    rcases i with ⟨a,j⟩
    cases a
    · exact h _ _ hx (integral_step hy j)
    · exact h _ _ (integral_step hx j) hy
  obtain ⟨t,ht⟩ := ht
  exact ⟨t-z,by rw [Directions.diff,ht,hz,Int.cast_sub]⟩

lemma atGrid.derived_int (h : atGrid f) (w : Fin d → ℕ) (i : Index d) (r : ℕ) :
    atGrid (derived w i r f) := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    unfold derived
    rw [List.replicate_succ, Directions.diffs]
    exact ih (h.diff w i)

def entry (i : Index d) (p : Point d) : ℝ := if i.1 then p.1 i.2 else p.2 i.2

lemma entry_int (i : Index d) {x y : Vec d} (hx : integral x) (hy : integral y) :
    ∃ n : ℤ, entry i (x,y) = n := by
  rcases i with ⟨a,j⟩
  cases a
  · exact hy j
  · exact hx j

lemma entry_word (w : Fin d → ℕ) (i : Index d) :
    Sharp.Balance.Word w (w i.2) (fun x y => entry i (x,y)) := by
  rcases i with ⟨a,j⟩
  cases a
  · exact Sharp.Balance.Word.snd j
  · exact Sharp.Balance.Word.fst j

lemma bin_word (w : Fin d → ℕ) (i : Index d) (r : ℕ) :
    Sharp.Balance.Word w (r * w i.2) (fun x y => bin r (entry i (x,y))) := by
  induction r with
  | zero => exact Sharp.Balance.Word.one
  | succ r ih =>
    have h : Sharp.Balance.Word w (w i.2) (fun _ _ => (r:ℝ)) := by
      simpa only [Rat.cast_natCast] using
        Sharp.Balance.Word.const (w := w) (k := w i.2) (r : ℚ)
    have hs := (ih.mul ((entry_word w i).sub h)).scale ((r:ℚ)+1)⁻¹
    simpa only [Nat.succ_mul,bin_succ,div_eq_inv_mul,Rat.cast_inv,Rat.cast_add,
      Rat.cast_natCast,Rat.cast_one] using hs

def restrictTo (s : Finset (Index d)) (x y : Vec d) : Point d :=
  (fun i => if (true,i) ∈ s then x i else 0,
   fun i => if (false,i) ∈ s then y i else 0)

@[simp] lemma restrict_empty (x y : Vec d) :
    restrictTo ∅ x y = 0 := by
  ext <;> simp [restrictTo]

@[simp] lemma restrict_univ (x y : Vec d) :
    restrictTo univ x y = (x,y) := by
  ext <;> simp [restrictTo]

lemma restrict_insert (w : Fin d → ℕ) {s : Finset (Index d)} {i : Index d} (hi : i ∉ s)
    (x y : Vec d) :
    restrictTo (insert i s) x y = moved w i (restrictTo s x y) (entry i (x,y)) := by
  rcases i with ⟨a,j⟩
  cases a <;> apply Prod.ext <;> funext l <;> by_cases hl : l = j <;>
    simp [restrictTo,moved,axes,dir,entry,axis,hl,hi]

#print axioms bin_word
#print axioms restrict_insert
end Grid
end Cyclic.Orders.Nil.Malcev
end
