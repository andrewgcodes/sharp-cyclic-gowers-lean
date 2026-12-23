import OrdersRectifyRoots
import OrdersOrderedMass

/-! A product of finite intervals has small boundary under
translations from a smaller box. The proof allows zero radii
and a zero-dimensional box. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
variable {I : Type} [Fintype I]

abbrev Sample (H : I → ℕ) := ∀ i, Fin (H i+1)

def base {H : I → ℕ} (y : Sample H) (i : I) := ((y i).val : ℤ)

lemma fst_fraction {H N : ℕ} :
    pr (fun i : Fin (H+1) => i.val < N) ≤ (N:ℝ)/(H+1) := by
  rw [Cube.pr_num,Counting.size,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let T := univ.filter fun i : Fin (H+1) => i.val < N
  have h : T.image Fin.val ⊆ range N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp hi).2
  have hh := card_le_card h
  rw [card_image_of_injective _ Fin.val_injective,card_range] at hh
  apply Nat.cast_le.mpr
  convert hh using 2
  ext i
  simp [T]

def boundary (H N : ℕ) (x : Fin (H+1)) := x.val < N ∨ x.rev.val < N

lemma boundary_le {H N : ℕ} :
    pr (boundary H N) ≤ (N:ℝ)/(H+1) + (N:ℝ)/(H+1) := by
  have h := fst_fraction (H:=H) (N:=N)
  have he : pr (fun i : Fin (H+1) => i.rev.val < N) ≤ (N:ℝ)/(H+1) :=
    (Cube.pr_equiv (Fin.revPerm) (fun i : Fin (H+1) => i.val < N)).le.trans h
  exact (Cube.union_bound _ _).trans (add_le_add h he)

theorem sample_fraction (H : I → ℕ) (i : I) (P : Fin (H i+1) → Prop) :
    pr (fun y : Sample H => P (y i)) = pr P := by
  let e := Equiv.piSplitAt i (fun j => Fin (H j+1))
  exact (Ordered.pr_bij e (fun z => P z.1)).trans (Cube.pr_pad _ _)

def Core (H N : I → ℕ) (x : Sample H) := ∀ i, ¬boundary (H i) (N i) (x i)

theorem boundary_mass (H N : I → ℕ)
    (hN : ∀ i, 200*Fintype.card I*N i ≤ H i) :
    pr (fun y => ¬Core H N y) ≤ 1/100 := by
  let d := Fintype.card I
  by_cases hd : d = 0
  · have h : IsEmpty I := Fintype.card_eq_zero_iff.mp hd
    have hh (y) : Core H N y := fun i => isEmptyElim i
    simp [hh,pr,Law.probability]
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h (i : I) : pr (fun y : Sample H => boundary (H i) (N i) (y i)) ≤
      1/(100*(d:ℝ)) := by
    rw [sample_fraction]
    apply boundary_le.trans
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : 200*(d:ℝ)*N i ≤ H i := by exact_mod_cast hN i
    linarith only [hc]
  apply le_trans _ ((Cube.pr_union_bound h).trans ?_)
  · exact Cube.pr_mono (fun y hy => by simpa only [Core,not_forall,not_not] using hy)
  change (d:ℝ)*(1/(100*d)) ≤ (1:ℝ)/100
  exact le_of_eq (by field_simp)

#print axioms boundary_mass
end Cyclic.Orders.Joint.Rectify
end
