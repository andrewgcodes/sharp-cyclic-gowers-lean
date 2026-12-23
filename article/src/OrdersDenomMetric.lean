import OrdersDenomMetricUpper
import OrdersPromoteUpper
import OrdersLayersCochain

/-! Integrate the cochain on the complementary axes and propagate the
result to every smaller support using the same generator list. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Coefficients Denom.Exact Moments Cube MetricFaces
open scoped Classical
set_option autoImplicit false

theorem metric_moments (k j a b : ℕ) (hj : j < k) : MetricMoments k j a b := by
  obtain ⟨F,hF,upper⟩ := upper_cochain k j hj.le
  obtain ⟨G,_,integrate⟩ := metric_cochain (k-j) a b (by omega)
  let N := 3^j * cost F G
  let C := N + G + 2^k*N + G*F + 1
  have hin : G*F ≤ C := by unfold C; omega
  have hout : 2^k*N ≤ C := by unfold C; omega
  have hbits : N+G ≤ C := by unfold C; omega
  refine ⟨C,by unfold C; omega,?_⟩
  intro L hL
  obtain ⟨P₀,hP₀⟩ := integrate L hL
  refine ⟨P₀,?_⟩
  intro p hp hlarge V _ _ B hB D η hη hsmall A hA h
  have hs : (G:ℝ)*((F:ℝ)*η) ≤ 1 := by
    rw [← mul_assoc,← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) hη).trans hsmall
  obtain ⟨R,hR⟩ := upper B hB hη A h
  obtain ⟨hr,hsr⟩ := MetricFaces.source hR hA
  obtain ⟨T,d,P,hd,ht,hP,hT,he⟩ :=
    hP₀ hlarge B hB (mul_nonneg (Nat.cast_nonneg _) hη) hs R hr hR.split hR.perm
  have hn : 1 ≤ L^G := Nat.one_le_pow _ _ (by omega)
  have hall := compare_all h hη hj.le hn (cost_pos hF G) (compare_top hF hη hn hR he)
  have hbudget : N * L^G ≤ L^C := by
    calc
      _ ≤ L^N * L^G := Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := N)).le.trans
        (Nat.pow_le_pow_left hL _))
      _ = L^(N+G) := (pow_add L N G).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hbits
  have hbase : L^G ≤ L^C := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨T,d,P,hd.trans hbase,ht.trans (Nat.pow_le_pow_right (by decide) hbase),
    fun i => (hsr (hP i)).mono hbase,fun x => (hsr (hT x)).mono hbase,?_⟩
  refine (pr_mono ?_).trans (hall.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hout) hη))
  intro c hc hg
  exact hc (fun u hu => fits.mono (hg u hu) hbudget)

#print axioms metric_moments
end Cyclic.Orders.Agreement
end
