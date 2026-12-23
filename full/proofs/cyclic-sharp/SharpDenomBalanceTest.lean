import SharpDenomBalanceLabels

/-! Character tests are exactly the nonzero layer characters annihilating
the appropriate graded bracket. In weight two the ordered C itself is killed. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

theorem ordered_axis {i j : Fin d} (h : i ≤ j) (x y : ℝ) :
    G.mul (axis i x) (axis j y) = axis i x + axis j y :=
  G.ordered _ _ (fun _ _ ha hb => by rwa [axis_support ha,axis_support hb])

theorem C_ordered {i j : Fin (count G 1)}
    (h : (place G 1 i).val ≤ (place G 1 j).val) :
    C G (axis i 1) (axis j 1) = 0 := by
  rw [C,s,s,lift_axis,lift_axis,ordered_axis G h,← lift_axis,← lift_axis,map_add,
    part_other G 2 _ (by decide),part_other G 2 _ (by decide),zero_add]

theorem on_axes {a b e : ℕ} (l : Z e) (A : Vec a →ₗ[ℝ] Vec b →ₗ[ℝ] Vec e)
    (h : ∀ i j, pairing l (A (axis i 1) (axis j 1)) = 0) (x : Vec a) (y : Vec b) :
    pairing l (A x y) = 0 := by
  rw [← unit_expansion x,← unit_expansion y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,h,smul_zero,
    Finset.sum_const_zero]

theorem kills_C_iff (l : Z (count G 2)) :
    (∀ a b, pairing l (C G a b) = 0) ↔ ∀ a b, pairing l (B G a b) = 0 := by
  constructor
  · intro h a b
    rw [B,map_sub,h,h,sub_zero]
  · intro h a b
    rw [← Clinear_apply]
    refine on_axes l (Clinear G) (fun i j => ?_) a b
    rw [Clinear_apply]
    rcases le_total (place G 1 i).val (place G 1 j).val with hij|hji
    · rw [C_ordered G hij,map_zero]
    · have he := h (axis i 1) (axis j 1)
      rwa [B,C_ordered G hji,sub_zero] at he

theorem layer_axis {i : Fin d} {k : ℕ} (hi : G.w i = k) :
    ∃ j : Fin (count G k), axis i 1 = lift G k (axis j 1) := by
  refine ⟨(place G k).symm ⟨i,hi⟩,?_⟩
  rw [lift_axis,Equiv.apply_symm_apply]

theorem comm_middle (a : Horiz G) (x : Middle G) :
    G.comm (s G a) (lift G 2 x) = lift G 3 (D G a x) := by
  simpa only [V,map_zero,add_zero] using comm_V G a x 0

theorem middle_comm (a : Horiz G) (x : Middle G) :
    G.comm (lift G 2 x) (s G a) = -lift G 3 (D G a x) := by
  have h : G.comm (lift G 2 x) (s G a) = G.inv (G.comm (s G a) (lift G 2 x)) := by
    simp only [Model.comm,G.inv_prod,G.inv_inv]
  rw [h,comm_middle]
  exact G.inv_unique (by rw [top_left,add_neg_cancel])

namespace Test

def one (l : Z (count G 1)) (hne : l ≠ 0) : Test G where
  k := 1
  pos := le_rfl
  le := by decide
  l := liftZ G 1 l
  ne := liftZ_ne G 1 hne
  support := liftZ_off G 1 l
  kills i j hij := by have := G.positive i; have := G.positive j; omega

def two (l : Z (count G 2)) (hne : l ≠ 0)
    (hC : ∀ a b, pairing l (C G a b) = 0) : Test G where
  k := 2
  pos := by decide
  le := by decide
  l := liftZ G 2 l
  ne := liftZ_ne G 2 hne
  support := liftZ_off G 2 l
  kills i j hij := by
    have := G.positive i
    have := G.positive j
    obtain ⟨a,ha⟩ := layer_axis G (i:=i) (k:=1) (by omega)
    obtain ⟨b,hb⟩ := layer_axis G (i:=j) (k:=1) (by omega)
    rw [pairing_liftZ,ha,hb]
    change pairing l (part G 2 (G.comm (s G _) (s G _))) = 0
    rw [comm_horizontal]
    exact (kills_C_iff G l).mp hC _ _

def three (l : Z (count G 3)) (hne : l ≠ 0)
    (hD : ∀ a x, pairing l (D G a x) = 0) : Test G where
  k := 3
  pos := by decide
  le := le_rfl
  l := liftZ G 3 l
  ne := liftZ_ne G 3 hne
  support := liftZ_off G 3 l
  kills i j hij := by
    have := G.positive i
    have := G.positive j
    rw [pairing_liftZ]
    by_cases h : G.w i = 1
    · obtain ⟨a,ha⟩ := layer_axis G h
      obtain ⟨x,hx⟩ := layer_axis G (i:=j) (k:=2) (by omega)
      rw [ha,hx]
      change pairing l (part G 3 (G.comm (s G _) _)) = 0
      rw [comm_middle,part_lift,hD]
    · obtain ⟨x,hx⟩ := layer_axis G (i:=i) (k:=2) (by omega)
      obtain ⟨a,ha⟩ := layer_axis G (i:=j) (k:=1) (by omega)
      rw [ha,hx]
      change pairing l (part G 3 (G.comm _ (s G _))) = 0
      rw [middle_comm,map_neg,part_lift,map_neg,hD,neg_zero]

variable {G} (L : Test G)

theorem kills_B (hk : L.k = 2) (a b : Horiz G) :
    pairing (partZ G 2 L.l) (B G a b) = 0 := by
  rw [← Blinear_apply]
  refine on_axes _ _ (fun i j => ?_) a b
  rw [Blinear_apply,← comm_horizontal,← L.pairing_part hk,s,s,lift_axis,lift_axis]
  apply L.kills
  rw [(place G 1 i).property,(place G 1 j).property,hk]

theorem kills_C (hk : L.k = 2) (a b : Horiz G) :
    pairing (partZ G 2 L.l) (C G a b) = 0 :=
  (kills_C_iff G _).mpr (L.kills_B hk) a b

theorem kills_D (hk : L.k = 3) (a : Horiz G) (x : Middle G) :
    pairing (partZ G 3 L.l) (D G a x) = 0 := by
  rw [← Dlinear_apply]
  refine on_axes _ _ (fun i j => ?_) a x
  rw [Dlinear_apply,pairing_partZ,← comm_middle,s,lift_axis,lift_axis]
  apply L.kills
  rw [(place G 1 i).property,(place G 2 j).property,hk]

end Test

#print axioms Test.one
#print axioms Test.two
#print axioms Test.three
#print axioms Test.kills_C
#print axioms Test.kills_D
end Cyclic.Sharp.Balance
end
