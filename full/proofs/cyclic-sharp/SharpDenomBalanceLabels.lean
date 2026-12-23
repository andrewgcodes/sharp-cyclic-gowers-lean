import SharpBalanceDefs

/-! Integer characters on the weight layers of an ordered coordinate model. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def partZ (k : ℕ) : Z d →ₗ[ℤ] Z (count G k) :=
  LinearMap.funLeft ℤ ℤ (fun i => (place G k i).val)

def liftZ (k : ℕ) : Z (count G k) →ₗ[ℤ] Z d where
  toFun l i := if h : G.w i = k then l ((place G k).symm ⟨i,h⟩) else 0
  map_add' _ _ := by funext i; by_cases h : G.w i = k <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : G.w i = k <;> simp [h]

variable (k : ℕ)
theorem partZ_apply (l : Z d) (i : Fin (count G k)) :
    partZ G k l i = l (place G k i).val := rfl

theorem liftZ_apply (l : Z (count G k)) (i : Fin d) :
    liftZ G k l i = if h : G.w i = k then l ((place G k).symm ⟨i,h⟩) else 0 := rfl

theorem liftZ_at (l : Z (count G k)) (i : Fin (count G k)) :
    liftZ G k l (place G k i).val = l i := by
  rw [liftZ_apply,dif_pos (place G k i).property]
  simp

theorem liftZ_off (l : Z (count G k)) (i : Fin d) (h : G.w i ≠ k) :
    liftZ G k l i = 0 := dif_neg h

@[simp] theorem partZ_liftZ (l : Z (count G k)) : partZ G k (liftZ G k l) = l :=
  funext (liftZ_at G k l)

theorem liftZ_partZ (l : Z d) (hs : ∀ i, G.w i ≠ k → l i = 0) :
    liftZ G k (partZ G k l) = l := by
  funext i
  rw [liftZ_apply]
  split
  next => rw [partZ_apply,Equiv.apply_symm_apply]
  next h => exact (hs _ h).symm

theorem liftZ_ne {l : Z (count G k)} (hl : l ≠ 0) : liftZ G k l ≠ 0 := by
  intro he
  apply hl
  rw [← partZ_liftZ G k l,he,map_zero]

theorem partZ_realZ (l : Z d) : realZ (partZ G k l) = part G k (realZ l) := rfl

theorem liftZ_realZ (l : Z (count G k)) : realZ (liftZ G k l) = lift G k (realZ l) := by
  funext i
  by_cases h : G.w i = k <;> simp [realZ,liftZ_apply,lift_apply,h]

theorem pairing_partZ (l : Z d) (y : Vec (count G k)) :
    pairing (partZ G k l) y = pairing l (lift G k y) := by
  conv_rhs => rw [← unit_expansion y]
  conv_lhs => rw [← unit_expansion y]
  simp only [map_sum,map_smul,lift_axis]
  apply Finset.sum_congr rfl
  intro i _
  simp [pairing,axis,partZ_apply]

theorem pairing_liftZ (l : Z (count G k)) (x : Vec d) :
    pairing (liftZ G k l) x = pairing l (part G k x) := by
  conv_rhs => rw [← partZ_liftZ G k l, pairing_partZ]
  change (∑ i, (liftZ G k l i : ℝ) * x i) =
    ∑ i, (liftZ G k l i : ℝ) * lift G k (part G k x) i
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : G.w i = k
  · rw [lift_part,if_pos h]
  · rw [liftZ_off G k l i h]
    simp

namespace Test
variable {G k} (L : Test G)

theorem reconstruct (hk : L.k = k) : liftZ G k (partZ G k L.l) = L.l :=
  liftZ_partZ G k L.l (hk ▸ L.support)

theorem part_ne (hk : L.k = k) : partZ G k L.l ≠ 0 := by
  intro he
  apply L.ne
  rw [← L.reconstruct hk,he,map_zero]

theorem pairing_part (hk : L.k = k) (x : Vec d) :
    pairing L.l x = pairing (partZ G k L.l) (part G k x) := by
  rw [← pairing_liftZ,L.reconstruct hk]

end Test

#print axioms pairing_partZ
#print axioms pairing_liftZ
#print axioms Test.pairing_part
end Cyclic.Sharp.Balance
end
