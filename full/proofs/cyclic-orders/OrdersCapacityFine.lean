import OrdersCapacityFull

/-! Coordinates which are integral at every input have zero
frequency and vanish on every short basis vector. This permits
the final split to recover earlier coarse tags exactly. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}

variable (A : Chart.Data n K C Z)

lemma zero_frequency {i : Fin r} (h : ∀ x, ∃ z : ℤ, Z x i = z) :
    A.χ i = 0 := by
  obtain ⟨z,hz⟩ := h 1
  obtain ⟨m,hm,he⟩ := A.graph_lift 1 i
  change (p:ℝ) * Z 1 i = m at hm
  change (m:ZMod p) = A.χ i*1 at he
  have ht : m = (p:ℤ)*z := by
    apply Int.cast_injective (α:=ℝ)
    rw [← hm,hz,Int.cast_mul,Int.cast_natCast]
  rw [mul_one,ht,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] at he
  exact he.symm

lemma reduced {i : Fin r} (h : A.χ i = 0) (hC : 2 ≤ C)
    {t : ZMod p} {β : Vec r} (hg : (t,β) ∈ graph A.χ)
    (hs : ‖β‖ ≤ NearFour.ShortGrid.radius C) : β i = 0 := by
  obtain ⟨m,hm,he⟩ := hg i
  change (p:ℝ)*β i = (m:ℝ) at hm
  change (m:ZMod p) = A.χ i*t at he
  rw [h,zero_mul] at he
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hw : β i = (z:ℝ) := by
    apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [hm,hz,Int.cast_mul,Int.cast_natCast]
  have hh : (1:ℝ) < (C:ℝ)^5 := one_lt_pow₀ (by exact_mod_cast (show 1 < C by omega)) (by decide)
  have hb : |β i| < 1 :=
    ((norm_le_pi_norm β i).trans hs).trans_lt ((div_lt_iff₀ (by positivity : (0:ℝ)<(C:ℝ)^5)).mpr (by rwa [one_mul]))
  rw [hw] at hb ⊢
  have hi : |z| < 1 := by exact_mod_cast hb
  rw [abs_lt] at hi
  rw [show z=0 by omega,Int.cast_zero]

theorem keep_integer {i : Fin r} (h : ∀ x, ∃ z : ℤ, Z x i = z)
    (hC : 2 ≤ C) {x y} (he : A.coarse x = A.coarse y) : Z x i = Z y i := by
  have hv (j) : NearFour.ShortGrid.col C (A.axis j) i = 0 := by
    unfold NearFour.ShortGrid.col
    split
    · exact reduced A (zero_frequency A h) hC (A.step j) (by assumption)
    rfl
  have hh := congrFun (A.difference _ _ he) i
  simp only [Pi.sub_apply,Chart.Data.vec,NearFour.ShortGrid.combine_apply,Finset.sum_apply,
    Pi.smul_apply,hv,smul_zero,sum_const_zero,sub_eq_zero] at hh
  exact hh

#print axioms keep_integer
end Cyclic.Orders.Joint.Capacity
end
