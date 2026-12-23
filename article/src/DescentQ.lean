import DescentPeriod

/-! Quadratic coordinates. The central coordinate of the bounded lift
is the supplied rational representative, including its full integer part.
The extra horizontal pair is zero in this block. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip Cube Denom.Return
set_option autoImplicit false

namespace QBlock
variable {p j m a : ℕ}

def raw (p : ℕ) (n : Fin j → ℤ) (t : Fin j → ℚ) (z : ℚ) : Block (Slot j) :=
  ⟨(Option.elim · 0 (fracCoord p n)), (Option.elim · 0 t), z⟩

lemma coherent (x : H p j) (h : Fin a → H p j) (t : Fin j → Vertex a → ℚ)
    (z : Vertex a → ℚ) (ht : ∀ i, Poly 1 (t i)) (hz : Poly 2 z) :
    Block.Coherent (fun u => raw p (along x h u) (fun i => t i u) (z u)) := by
  refine ⟨?_,?_,hz⟩
  · rintro (_|i)
    · exact Poly.const _
    · exact frac_poly x h i
  · rintro (_|i)
    · exact Poly.const _
    · exact ht i

variable [NeZero p]

def chosen (w : H p j) (r : J p j → ℚ) (y : H p j) : Block (Slot j) :=
  raw p (canon y) (fun i => Int.fract (vertical r (unitJ p i) (slice w y))) (r (slice w y))

lemma bounded (w : H p j) (r : J p j → ℚ) (h : ∀ x, |r x| ≤ (2:ℚ)^m) (y : H p j) :
    Block.Bounded m (chosen w r y) := by
  refine ⟨?_,?_,h _⟩
  · rintro (_|i)
    · change |(0:ℚ)| ≤ _
      simp only [abs_zero]
      positivity
    · exact frac_bound y i
  · rintro (_|i)
    · change |(0:ℚ)| ≤ _
      simp only [abs_zero]
      positivity
    · exact fract_bound _

variable {r : J p j → ℚ}

omit [NeZero p] in
lemma central (hr : QuadraticMod r) (v : J p j) (k : Fin j → ℤ) (t : Fin j → ℚ) (z : ℚ)
    (ht : ∀ i, Whole (vertical r (unitJ p i) v - t i)) (hz : Whole (r v - z)) :
    Whole (r (v + p • periodVector p k) - z - ∑ i, t i * (k i : ℚ)) := by
  have e := Whole.sum (fun i => (k i : ℚ) * (vertical r (unitJ p i) v - t i))
    (fun i => Whole.mul ⟨k i,rfl⟩ (ht i))
  simp only [mul_sub,sum_sub_distrib] at e
  simp_rw [mul_comm (t _) _]
  convert ((hr.period_sum v k).add hz).add e using 1
  abel

lemma compatible (hr : QuadraticMod r) (w y : H p j) (n k : Fin j → ℤ)
    (v : J p j) (hc : Carries y n k) (hv : slice w y = v + p • periodVector p k)
    (t : Fin j → ℚ) (z : ℚ) (ht : ∀ i, Whole (vertical r (unitJ p i) v - t i))
    (hz : Whole (r v - z)) : Block.Compatible (raw p n t z) (chosen w r y) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i)
    · exact (show Whole ((0:ℚ)-0) by simpa using Whole.zero)
    · exact hc.frac_whole i
  · rintro (_|i)
    · exact (show Whole ((0:ℚ)-0) by simpa using Whole.zero)
    · change Whole (Int.fract (vertical r (unitJ p i) (slice w y)) - t i)
      rw [hv]
      convert ((Whole.fract (vertical r (unitJ p i) (v + p • periodVector p k))).add
        (hr.vertical_period v (unitJ p i) (periodVector p k))).add (ht i) using 1
      abel
  · rw [Fintype.sum_option]
    simp only [chosen,raw,Option.elim,zero_mul,zero_add,hc.frac,hv]
    exact central hr v k t z ht hz

theorem polynomial (w : H p j) (hr : QuadraticMod r) :
    Block.Polynomial (chosen w r) := by
  intro a x h
  have hs := hr.lifts (slice w x) (fun l => rep (h l))
  obtain ⟨z,hz,ez⟩ := hs
  choose t ht et using fun i =>
    (hr.linear (p • unitJ p i)).lifts (slice w x) (fun l => rep (h l))
  refine ⟨_,coherent x h t z ht hz,?_⟩
  intro u
  obtain ⟨k,hk⟩ := carries x h u
  exact compatible hr w _ _ k (cover w x h u) hk (hk.slice_eq w x h u) _ _ (fun i => et i u)
    (ez u)

theorem provides (w : H p j) (hr : QuadraticMod r) (hb : ∀ x, |r x| ≤ (2:ℚ)^m) :
    Block.Provides (Slot j) m (fun y => r (slice w y)) :=
  ⟨chosen w r,polynomial w hr,bounded w r hb,fun _ => rfl⟩

#print axioms provides

end QBlock
end Cyclic.Descent
