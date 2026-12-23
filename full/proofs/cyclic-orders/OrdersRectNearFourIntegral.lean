import OrdersReturnNearFourWord
import DenomExactBox

/-! Horizontal cancellation on arbitrary formal words. The coordinates
need not be centered and there is no bound on the linear readout. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical
set_option autoImplicit false
variable {p d n l : ℕ} [hp : Fact (Nat.Prime p)]

namespace Three

lemma eval_cast (w : Formal (ZMod p)) (a : ZMod p) :
    ((w.eval (fun x => ((a*x).val:ℤ)) : ℤ) : ZMod p) = a * w.eval id := by
  simp only [Formal.eval,zsmul_eq_mul,Int.cast_id,Int.cast_sum, Int.cast_mul, Int.cast_sub,
    Int.cast_natCast,ZMod.natCast_zmod_val,id_eq,mul_sum,mul_sub]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_lift (w : Formal (ZMod p)) (a : ZMod p) (u : ZMod p → ℤ)
    {f : ZMod p → ℝ} (h : ∀ x, f x = ((a*x).val:ℝ)/p + u x) :
    w.eval f = ((w.eval (fun x => ((a*x).val:ℤ)) : ℤ):ℝ)/p + ((w.eval u : ℤ) : ℝ) := by
  simp only [Formal.eval,h,zsmul_eq_mul,Int.cast_id,Int.cast_sum,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Finset.sum_div,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_bound {f : ZMod p → ℝ} (h : ∀ x, |f x| ≤ (2:ℝ)^n)
    {w : Formal (ZMod p)} (hw : w.length ≤ 2^l) : |w.eval f| ≤ (2:ℝ)^(l+n+1) := by
  have hs : (w.length:ℝ) ≤ 2^l := by exact_mod_cast hw
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, ((w z).natAbs:ℝ) * ((2:ℝ)^n + 2^n) := by
      apply sum_le_sum
      intro z _
      rw [zsmul_eq_mul,abs_mul,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h _) (h _))) (by positivity)
    _ = (w.length:ℝ) * ((2:ℝ)^n + 2^n) := by rw [← sum_mul,Formal.length,Nat.cast_sum]
    _ ≤ 2^l * ((2:ℝ)^n + 2^n) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [pow_succ,pow_add]; ring

end Three

theorem horizontal_integer {Z : ZMod p → Vec d} (hZ : Lifts n Z) {w : Formal (ZMod p)}
    (hw : w.length ≤ 2^l) (he : w.eval id = 0) (i : Fin d) :
    ∃ z : ℤ, z.natAbs ≤ 2^(l+n+1) ∧ w.eval Z i = z := by
  obtain ⟨a,ha⟩ := hZ.character i
  choose u hu using ha
  have h := Three.eval_cast w a
  rw [he,mul_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨m,hm⟩ := h
  have hpi : 0 < p := hp.out.pos
  have eq : w.eval Z i = ((m + w.eval u : ℤ) : ℝ) := by
    rw [Formal.eval_apply,Three.eval_lift w a u hu,hm,Int.cast_mul,Int.cast_natCast,
      mul_div_cancel_left₀ _ (by positivity),Int.cast_add]
  refine ⟨_,?_,eq⟩
  have hb := Three.eval_bound (fun x => hZ.bound x i) hw
  rw [← Formal.eval_apply,eq,← Int.cast_abs,Int.abs_eq_natAbs] at hb
  exact_mod_cast hb

theorem horizontal_box {Z : ZMod p → Vec d} (hZ : Lifts n Z) {w : Formal (ZMod p)}
    (hw : w.length ≤ 2^l) (he : w.eval id = 0) (U : Vec d →ₗ[ℝ] ℝ) :
    IBox (l+n+1) (fun i => U (Pi.single i 1)) (w.eval (fun x => U (Z x))) := by
  choose z hz h using horizontal_integer hZ hw he
  refine ⟨z,hz,?_⟩
  have heq : w.eval (fun x => U (Z x)) = U (w.eval Z) := by
    simp only [Formal.eval,map_sum,map_zsmul,map_sub]
  have hs : w.eval Z = ∑ i, z i • (Pi.single i 1 : Vec d) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,h i]
  rw [heq,hs,map_sum]
  exact sum_congr rfl fun _ _ => map_zsmul _ _ _

#print axioms horizontal_integer
#print axioms horizontal_box
end Cyclic.Orders.NearFour
end
