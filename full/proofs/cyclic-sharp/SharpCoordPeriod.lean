import SharpCoordShift

/-! At shift p the reduced left factor vanishes. The two aligned
cycles therefore differ by a vertical lattice element at every integer.
Take the first or second difference, then apply the admissible label. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

lemma integral_aligned {x y : Vec d} (h : G.EquivMod x y)
    (he : part G 1 x = part G 1 y) : integral (y-x) := by
  obtain ⟨b,hb,rfl⟩ := Model.equiv_iff.mp h
  rw [first_mul] at he
  have hz : part G 1 b = 0 := (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hv : b = V G (part G 2 b) (part G 3 b) := by
    have hp := point_parts G b
    rw [hz,point,s,map_zero,zero_add] at hp
    exact hp.symm
  have hm : G.mul x b = x + b := by
    rw [hv,← point_parts G x,point_right]
    simp only [point,V,map_add]
    abel
  rwa [hm,add_sub_cancel_left]

namespace Cycle
variable (g : Cycle G p)

theorem x_period : g.x p = 0 := by
  have he := g.periodic p 0 (by simp)
  rw [g.zero] at he
  have hx := (G.fundamental (g.path p)).choose_spec.1
  exact G.box_unique (g.x_box p) (fun _ => ⟨le_rfl,zero_lt_one⟩) (hx.symm.trans he)

theorem shift_period_integral (n : ℤ) : integral ((g.shift p).path n - g.path n) := by
  apply integral_aligned (G := G)
  · have h := g.shift_project p n
    rw [g.x_period,G.zero_mul] at h
    exact (g.periodic n (n+p) (by simp)).trans (G.project_eq.mp h.symm)
  rw [g.first,(g.shift p).first,g.shift_a]

lemma integral_t : integral (g.t p) := by
  have h := integral_part G 2 (g.shift_period_integral 1)
  rw [map_sub,middle,middle,g.shift_c] at h
  simpa only [Int.cast_one,one_smul,one_pow,add_sub_add_right_eq_sub,g.shift_b] using h

theorem period_middle (l : Z (count G 2)) (hC : ∀ a b, pairing l (C G a b) = 0) :
    ∃ m : ℤ, (p:ℝ)*pairing l ((2:ℝ) • g.c) = m := by
  obtain ⟨m,hm⟩ := pairing_whole l g.integral_t
  refine ⟨m,?_⟩
  simp only [t,map_sub,hC,sub_zero,map_smul,smul_eq_mul,Int.cast_natCast] at hm
  rw [← hm,map_smul,smul_eq_mul]
  ring

theorem period_top (l : Z (count G 3)) (hD : ∀ a x, pairing l (D G a x) = 0) :
    ∃ m : ℤ, (p:ℝ)*pairing l ((6:ℝ) • g.w) = m := by
  obtain ⟨a,ha⟩ := pairing_whole l (integral_part G 3 (g.shift_period_integral 1))
  obtain ⟨b,hb⟩ := pairing_whole l (integral_part G 3 (g.shift_period_integral 2))
  have he := g.shift_v p l hD
  simp only [map_sub,top,g.shift_w,map_add,map_smul,smul_eq_mul,Int.cast_ofNat,
    Int.cast_one,Int.cast_natCast] at ha hb he
  refine ⟨b-2*a,?_⟩
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,map_smul,smul_eq_mul]
  linear_combination hb - 2 * ha - 2 * he

end Cycle

theorem Test.period_value (L : Test G) (g : Cycle G p) :
    ∃ m : ℤ, (p:ℝ) * L.value g.path = m := by
  have he : L.k = 1 ∨ L.k = 2 ∨ L.k = 3 := by
    have := L.pos
    have := L.le
    omega
  rcases he with he|he|he
  · rw [L.value_one he,← smul_eq_mul,← map_smul]
    exact pairing_whole _ g.integral_a
  · rw [L.value_two he]
    exact g.period_middle _ (L.kills_C he)
  rw [L.value_three he]
  exact g.period_top _ (L.kills_D he)

#print axioms Cycle.shift_period_integral
#print axioms Cycle.period_middle
#print axioms Cycle.period_top
#print axioms Test.period_value
end Cyclic.Sharp.Balance
