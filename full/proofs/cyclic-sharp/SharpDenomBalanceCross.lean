import SharpDenomBalanceTest
import SharpDenomBalanceCocycle

/-! A top character annihilating the mixed bracket has bilinear error.
Consequently the cross polynomial of every test drops a full weight. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

theorem ordered_horizontal {x y : Vec d}
    (hxy : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    G.mul (s G (part G 1 x)) (s G (part G 1 y)) =
      s G (part G 1 x) + s G (part G 1 y) := by
  apply G.ordered
  intro i j hi hj
  simp only [s,lift_part] at hi hj
  exact hxy i j (fun e => hi (by simp [e])) (fun e => hj (by simp [e]))

theorem F_bilinear (l : Z (count G 3)) (hD : ∀ a x, pairing l (D G a x) = 0) :
    ∃ A : Horiz G →ₗ[ℝ] Horiz G →ₗ[ℝ] ℝ, ∀ a b, pairing l (F G a b) = A a b := by
  let f := fun x y : Vec d => pairing l (F G (part G 1 x) (part G 1 y))
  have hf : OrderedCocycle f := by
    constructor
    · intro x y z
      have e := hD (part G 1 z) (C G (part G 1 x) (part G 1 y))
      rw [associator,map_sub,sub_eq_zero,map_add,map_add] at e
      simp only [f,map_add]
      exact e
    · intro x y h
      dsimp only [f,F]
      rw [ordered_horizontal G h,map_add,s,s,part_other G 3 _ (by decide),
         part_other G 3 _ (by decide),add_zero,map_zero]
    · have hs : Continuous (fun x : Vec d => s G (part G 1 x)) :=
        (lift G 1).continuous_of_finiteDimensional.comp (part G 1).continuous_of_finiteDimensional
      exact (pairing l).continuous_of_finiteDimensional.comp
        ((part G 3).continuous_of_finiteDimensional.comp
          (G.continuous_mul.comp ((hs.comp continuous_fst).prodMk (hs.comp continuous_snd))))
  obtain ⟨A,hA⟩ := hf.bilinear
  refine ⟨LinearMap.BilinForm.comp A (lift G 1) (lift G 1),fun a b => ?_⟩
  simpa only [f,part_lift] using! hA (lift G 1 a) (lift G 1 b)

theorem F_cross (l : Z (count G 3)) (hD : ∀ a x, pairing l (D G a x) = 0) :
    Cross G.w 2 (fun x y => pairing l (F G (part G 1 x) (part G 1 y))) := by
  obtain ⟨A,hA⟩ := F_bilinear G l hD
  have he (x y : Vec d) : pairing l (F G (part G 1 x) (part G 1 y)) =
      ∑ i, ∑ j, pairing l (F G (axis i 1) (axis j 1)) *
        (x (place G 1 i).val * y (place G 1 j).val) := by
    rw [hA]
    conv_lhs => rw [← unit_expansion (part G 1 x),← unit_expansion (part G 1 y)]
    rw [map_sum A,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul A,LinearMap.smul_apply,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,smul_eq_mul,hA,part_apply,part_apply]
    ring
  simp_rw [he]
  refine Cross.sum (fun i => Cross.sum fun j => ?_)
  obtain ⟨z,hz⟩ := pairing_whole l (F_integral G (integral_unit i) (integral_unit j))
  have h : Cross G.w 2 (fun x y => x (place G 1 i).val * y (place G 1 j).val) :=
    (Cross.pair (w := G.w) _ _).mono (by rw [(place G 1 i).property,(place G 1 j).property])
  simpa only [Rat.cast_intCast,hz] using h.scale (z:ℚ)

namespace Test
variable {G} (L : Test G)

theorem correction_one (hk : L.k = 1) (x y : Vec d) :
    pairing L.l (G.mul x y - x - y) = 0 := by
  rw [L.pairing_part hk,map_sub (part G 1),map_sub (part G 1),first_mul,add_sub_cancel_left,sub_self,map_zero]

theorem correction_two (hk : L.k = 2) (x y : Vec d) :
    pairing L.l (G.mul x y - x - y) = 0 := by
  rw [L.pairing_part hk,← point_parts G x,← point_parts G y,mul_point,
    map_sub (part G 2),map_sub (part G 2),part_two,part_two,part_two]
  simp only [map_sub,map_add,L.kills_C hk]
  abel

theorem correction_three (hk : L.k = 3) (x y : Vec d) :
    pairing L.l (G.mul x y - x - y) =
      pairing (partZ G 3 L.l) (F G (part G 1 x) (part G 1 y)) := by
  rw [L.pairing_part hk,← point_parts G x,← point_parts G y,mul_point,
    map_sub (part G 3),map_sub (part G 3),part_three,part_three,part_three,part_one,part_one]
  simp only [map_sub,map_add,L.kills_D hk]
  abel

theorem cross : Cross G.w (L.k-1) (fun x y => pairing L.l (G.mul x y - x - y)) := by
  have h : L.k = 1 ∨ L.k = 2 ∨ L.k = 3 := by
    have := L.pos
    have := L.le
    omega
  rcases h with hk|hk|hk
  · simp_rw [L.correction_one hk]
    exact Cross.zero
  · simp_rw [L.correction_two hk]
    exact Cross.zero
  · simp_rw [L.correction_three hk,hk]
    exact F_cross G _ (L.kills_D hk)

end Test

#print axioms F_bilinear
#print axioms F_cross
#print axioms Test.cross
end Cyclic.Sharp.Balance
end
