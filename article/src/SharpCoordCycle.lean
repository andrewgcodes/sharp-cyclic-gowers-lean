import SharpCoordCycleDefs

/-! Polynomial cycles in the three weight layers. The linear and
quadratic corrections in the last coordinate are kept explicitly. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

open Finset

lemma curve_expansion {k : ℕ} {f : ℤ → ℝ} (hf : curveGrading.deg k f) :
    ∃ c : ℕ → ℝ, ∀ n : ℤ, f n = ∑ i ∈ range (k+1), c i * (n:ℝ)^i := by
  obtain ⟨q,hq,he⟩ := hf
  refine ⟨q.coeff,fun n => ?_⟩
  rw [he]
  conv => lhs; rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq),Polynomial.eval_finsetSum]
  simp

lemma curve_part {f : ℤ → Vec d} (hf : G.Curve f) (k : ℕ) (i : Fin (count G k)) :
    curveGrading.deg k (fun n => part G k (f n) i) := by
  have h := hf (place G k i).val
  rw [(place G k i).property] at h
  exact h

namespace Cycle
variable (g : Cycle G p)

lemma expansion (k : ℕ) (i : Fin (count G k)) :
    ∃ c : ℕ → ℝ, c 0 = 0 ∧ ∀ n : ℤ, part G k (g.path n) i =
      ∑ j ∈ range (k+1), c j * (n:ℝ)^j := by
  obtain ⟨c,hc⟩ := curve_expansion (curve_part g.curve k i)
  refine ⟨c,?_,hc⟩
  have e := hc 0
  simp only [g.zero,map_zero,Pi.zero_apply,Int.cast_zero] at e
  rw [sum_eq_single 0] at e
  · simpa using e.symm
  · intro j _ hj
    simp [zero_pow hj]
  · simp

theorem first (n : ℤ) : part G 1 (g.path n) = (n:ℝ) • g.a := by
  ext i
  obtain ⟨c,h0,he⟩ := g.expansion 1 i
  simp only [a,lead,map_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he]
  norm_num [sum_range_succ,h0]
  ring

theorem middle (n : ℤ) : part G 2 (g.path n) = (n:ℝ) • g.b + (n:ℝ)^2 • g.c := by
  ext i
  obtain ⟨c',h0,he⟩ := g.expansion 2 i
  simp only [b,c,lead,map_add,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  norm_num [sum_range_succ,h0]
  ring

theorem top (n : ℤ) :
    part G 3 (g.path n) = (n:ℝ) • g.u + (n:ℝ)^2 • g.v + (n:ℝ)^3 • g.w := by
  ext i
  obtain ⟨c',h0,he⟩ := g.expansion 3 i
  simp only [u,v,w,lead,map_add,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  norm_num [sum_range_succ,h0]
  ring

theorem formula (n : ℤ) :
    g.path n = point G ((n:ℝ) • g.a) ((n:ℝ) • g.b + (n:ℝ)^2 • g.c)
      ((n:ℝ) • g.u + (n:ℝ)^2 • g.v + (n:ℝ)^3 • g.w) := by
  rw [← g.first,← g.middle,← g.top,point_parts]

lemma integral_period : integral (g.path p) := by
  have hh := g.periodic 0 (p:ℤ) (by simp)
  simpa [Model.EquivMod,g.zero] using hh

theorem integral_a : integral ((p:ℝ) • g.a) := by
  have h := integral_part G 1 g.integral_period
  rwa [g.first,Int.cast_natCast] at h

end Cycle

lemma curve_of_parts {f : ℤ → Vec d}
    (h : ∀ k, 1 ≤ k → k ≤ 3 → ∀ i, curveGrading.deg k (fun n => part G k (f n) i)) :
    G.Curve f := by
  intro i
  have e := h (G.w i) (G.positive i) (G.degree i) ((place G _).symm ⟨i,rfl⟩)
  simp only [part_apply,Equiv.apply_symm_apply] at e
  exact e

theorem curve_point (G : Model d) (a : Horiz G) (b c : Middle G) (u v w : Top G) :
    G.Curve (fun n : ℤ => point G ((n:ℝ) • a) ((n:ℝ) • b + (n:ℝ)^2 • c)
      ((n:ℝ) • u + (n:ℝ)^2 • v + (n:ℝ)^3 • w)) := by
  have h₁ (z : ℝ) : curveGrading.deg 1 (fun n => (n:ℝ)*z) := by
    simpa only [mul_comm z] using curveGrading.scale z curve_id
  have h (k : ℕ) (z : ℝ) : curveGrading.deg k (fun n => (n:ℝ)^k*z) := by
    simpa only [mul_comm z] using curveGrading.scale z (curveGrading.pow curve_id k)
  apply curve_of_parts
  intro k hlo hhi
  interval_cases k <;> intro i <;>
    simp only [part_one,part_two,part_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · exact h₁ _
  · exact curveGrading.add (curveGrading.mono (by decide : 1 ≤ 2) (h₁ _)) (h 2 _)
  · exact curveGrading.add (curveGrading.add (curveGrading.mono (by decide : 1 ≤ 3) (h₁ _))
      (curveGrading.mono (by decide : 2 ≤ 3) (h 2 _))) (h 3 _)

#print axioms Cycle.formula
#print axioms Cycle.integral_a
#print axioms curve_point
end Cyclic.Sharp.Balance
