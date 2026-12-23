import GowersOrthogonality

/-! Pairwise collision probability and the exact law of a random labeling
restricted to eight distinct inputs. -/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open Counting
open scoped Classical

theorem uniform_fibre {V : Type} [AddCommGroup V] [Fintype V] (π : V → H)
    (hadd : ∀ x y, π (x+y) = π x + π y) (hs : Function.Surjective π) (a : H) :
    Cube.pr (fun x => π x = a) = 1 / size H := by
  have he (b : H) : Cube.pr (fun x => π x = a) = Cube.pr (fun x => π x = b) := by
    obtain ⟨y,hy⟩ := hs (a-b)
    rw [← Cube.pr_shift (fun x => π x = a) y]
    refine Cube.pr_congr fun x => ?_
    rw [hadd, hy, ← eq_sub_iff_add_eq, sub_sub_cancel]
  rw [eq_div_iff (size_pos H).ne', mul_comm]
  calc
    _ = ∑ _ : H, Cube.pr (fun x => π x = a) := by simp [size]
    _ = ∑ b : H, Cube.pr (fun x => π x = b) := sum_congr rfl (fun b _ => he b)
    _ = 1 := by
      simp only [pr_expect, ← expect_sum_comm]
      simp

omit [Fintype H] in
theorem bit_sep {i j : Bool} (hij : i ≠ j) (t : H) :
    ∃ u, Cube.addAt i u - Cube.addAt j u = t := by
  cases i <;> cases j
  · contradiction
  · exact ⟨-t, by simp [Cube.addAt]⟩
  · exact ⟨t, by simp [Cube.addAt]⟩
  · contradiction

omit [Fintype H] in
theorem vertex_sub_onto {i j : Cube.Idx} (hij : i ≠ j) :
    Function.Surjective (fun q : Cube.Box H => Cube.vertex i q - Cube.vertex j q) := by
  intro t
  have hz (u : Bool) : Cube.addAt u (0:H) = 0 := by simp [Cube.addAt]
  by_cases h : i.1 = j.1
  · by_cases h' : i.2.1 = j.2.1
    · obtain ⟨u,hu⟩ := bit_sep (show i.2.2 ≠ j.2.2 by
        intro e; exact hij (Prod.ext h (Prod.ext h' e))) t
      exact ⟨(0,0,0,u), by simp only [Cube.vertex, Cube.shift, hz, zero_add, hu]⟩
    · obtain ⟨u,hu⟩ := bit_sep h' t
      exact ⟨(0,0,u,0), by simp only [Cube.vertex, Cube.shift, hz, zero_add, add_zero, hu]⟩
  · obtain ⟨u,hu⟩ := bit_sep h t
    exact ⟨(0,u,0,0), by simp only [Cube.vertex, Cube.shift, hz, zero_add, add_zero, hu]⟩

theorem pair_collision {i j : Cube.Idx} (hij : i ≠ j) :
    Cube.pr (fun q : Cube.Box H => Cube.vertex i q = Cube.vertex j q) = 1 / size H := by
  have h := uniform_fibre _ (fun x y => by
    rw [Cube.vertex_add, Cube.vertex_add]; abel) (vertex_sub_onto (H := H) hij) (0 : H)
  simpa only [sub_eq_zero] using h

def Distinct (q : Cube.Box H) := Function.Injective (fun i => Cube.vertex i q)

abbrev OrderedPair := {q : Fin 8 × Fin 8 // q.1 < q.2}

theorem pair_count : size OrderedPair = 28 := by
  have h : Fintype.card OrderedPair = 28 := by decide
  rw [size, h]
  norm_num

def idxFin : Cube.Idx ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by simp [Cube.Idx, Fintype.card_prod])

theorem collisions : Cube.pr (fun q : Cube.Box H => ¬Distinct q) ≤ 28 / size H := by
  let P := fun (a : OrderedPair) (q : Cube.Box H) =>
    Cube.vertex (idxFin.symm a.val.1) q = Cube.vertex (idxFin.symm a.val.2) q
  have hp : ∀ a, Cube.pr (P a) ≤ 1 / size H :=
    fun a => (pair_collision (idxFin.symm.injective.ne a.property.ne)).le
  have h := Cube.pr_union_bound (P := P) hp
  rw [pair_count, ← mul_div_assoc, mul_one] at h
  apply le_trans _ h
  apply Cube.pr_mono
  intro q hq
  unfold Distinct Function.Injective at hq
  push Not at hq
  obtain ⟨i,j,he,hne⟩ := hq
  rcases lt_or_gt_of_ne (idxFin.injective.ne hne) with hl|hl
  · exact ⟨⟨(idxFin i,idxFin j),hl⟩,by simpa [P] using he⟩
  · exact ⟨⟨(idxFin j,idxFin i),hl⟩,by simpa [P] using he.symm⟩

theorem label_probability {q : Cube.Box H} (hq : Distinct q) (v : Cube.Idx → ZMod 3) :
    Cube.pr (fun r : H → ZMod 3 => (fun i => r (Cube.vertex i q)) = v) = 1 / (3:ℝ)^8 := by
  have hs : Function.Surjective (fun (r : H → ZMod 3) i => r (Cube.vertex i q)) :=
    Function.Injective.surjective_comp_right hq
  rw [uniform_fibre _ (fun _ _ => rfl) hs]
  have h8 : Fintype.card Cube.Idx = 8 := by simp [Cube.Idx, Fintype.card_prod]
  simp only [size, Fintype.card_fun, h8, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

#print axioms collisions
#print axioms label_probability
end Cyclic.Gowers
