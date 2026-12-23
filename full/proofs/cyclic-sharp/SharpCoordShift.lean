import SharpCoordShiftLower
import SharpDenomBalanceCross

/-! The middle coefficient of the top coordinate after translating
a cycle. Characters killing D reduce the correction to a bilinear one. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

namespace Cycle
variable (g : Cycle G p)

lemma shift_top (h n : ℤ) (l : Z (count G 3)) (hD : ∀ a x, pairing l (D G a x) = 0)
    (A : Horiz G →ₗ[ℝ] Horiz G →ₗ[ℝ] ℝ) (hA : ∀ a b, pairing l (F G a b) = A a b) :
    pairing l (part G 3 (g.path (n+h))) =
      pairing l (part G 3 (g.path h)) + pairing l (part G 3 ((g.shift h).path n)) +
      (n:ℝ) * (A (part G 1 (g.x h)) g.a + A g.a (part G 1 (g.gamma h))) := by
  rw [← g.shift_recover h n,← g.x_mul_gamma h]
  simp only [top_product,first_mul,(g.shift h).first,g.shift_a,map_sub,map_add,hD,hA,
    map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem shift_v (h : ℤ) (l : Z (count G 3)) (hD : ∀ a x, pairing l (D G a x) = 0) :
    pairing l ((g.shift h).v - g.v) = (3*(h:ℝ))*pairing l g.w := by
  obtain ⟨A,hA⟩ := F_bilinear G l hD
  have h1 := g.shift_top h 1 l hD A hA
  have h2 := g.shift_top h 2 l hD A hA
  simp only [top,g.shift_w,map_add,map_smul,smul_eq_mul,Int.cast_add,Int.cast_ofNat,
    Int.cast_one] at h1 h2
  rw [map_sub]
  linear_combination h1 - h2 / 2

end Cycle

namespace Test
variable (L : Test G)
lemma value_one (hk : L.k = 1) (g : Cycle G p) :
    L.value g.path = pairing (partZ G 1 L.l) g.a := by
  rw [value,hk,L.pairing_part hk,g.lead_one]

lemma value_two (hk : L.k = 2) (g : Cycle G p) :
    L.value g.path = pairing (partZ G 2 L.l) ((2:ℝ) • g.c) := by
  rw [value,hk,L.pairing_part hk,g.lead_two]

lemma value_three (hk : L.k = 3) (g : Cycle G p) :
    L.value g.path = pairing (partZ G 3 L.l) ((6:ℝ) • g.w) := by
  rw [value,hk,L.pairing_part hk,g.lead_three]

theorem one_value (l : Z (count G 1)) (hne : l ≠ 0) (g : Cycle G p) :
    (one G l hne).value g.path = pairing l g.a := by
  change pairing (liftZ G 1 l) (lead 1 g.path) = _
  rw [pairing_liftZ,g.lead_one]

theorem two_value (l : Z (count G 2)) (hne : l ≠ 0) (hC : ∀ a b, pairing l (C G a b) = 0)
    (g : Cycle G p) : (two G l hne hC).value g.path = pairing l ((2:ℝ) • g.c) := by
  change pairing (liftZ G 2 l) (lead 2 g.path) = _
  rw [pairing_liftZ,g.lead_two]

theorem three_value (l : Z (count G 3)) (hne : l ≠ 0) (hD : ∀ a x, pairing l (D G a x) = 0)
    (g : Cycle G p) : (three G l hne hD).value g.path = pairing l ((6:ℝ) • g.w) := by
  change pairing (liftZ G 3 l) (lead 3 g.path) = _
  rw [pairing_liftZ,g.lead_three]

theorem value_shift (g : Cycle G p) (h : ℤ) : L.value (g.shift h).path = L.value g.path := by
  have he : L.k = 1 ∨ L.k = 2 ∨ L.k = 3 := by
    have := L.pos
    have := L.le
    omega
  rcases he with he|he|he
  · rw [L.value_one he,L.value_one he,g.shift_a]
  · rw [L.value_two he,L.value_two he,g.shift_c]
  rw [L.value_three he,L.value_three he,g.shift_w]

end Test
#print axioms Cycle.shift_v
#print axioms Test.value_shift
end Cyclic.Sharp.Balance
