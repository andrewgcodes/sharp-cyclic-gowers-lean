import OrdersNetworkQuantGroup
import GowersExtraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Gowers (e e_int)

lemma read_at_graph {x : Vec d} {J : Coeff G} (hJ : Whole G J) {z : Vec (dim G)}
    (he : (group G).EquivMod ((lift G J hJ).toFun x) ((raw G).decode z)) :
    ∃ n : ℤ, read G (coeff G z) (G.inv x) = read G J (G.inv x) + (n:ℝ) := by
  obtain ⟨u,hu,h⟩ := ((raw G).decode_equiv_iff (graph G J x) z).mp he
  change op G (graph G J x) u = z at h
  obtain ⟨m,hm⟩ := read_whole G (coeff_whole G hu) integral_zero
  obtain ⟨n,hn⟩ := read_whole G hJ integral_zero
  refine ⟨m-n,?_⟩
  rw [← h,coeff_op,coeff_graph,show base G (graph G J x) = x from base_pack _ _ _,
    read_add,read_sub,read_act,read_act,G.inv_mul,hm,hn,Int.cast_sub]
  ring

def phase (E : Coeff G) (z : Vec (dim G)) : ℝ :=
  read G E (G.inv (base G z)) + read G (coeff G z) (G.inv (base G z))

lemma base_equiv {x y} (he : (group G).EquivMod ((raw G).decode x) ((raw G).decode y)) :
    G.EquivMod (base G x) (base G y) := by
  obtain ⟨u,hu,h⟩ := ((raw G).decode_equiv_iff x y).mp he
  exact Model.equiv_iff.mpr ⟨_,base_integral G hu,(base_op G x u).symm.trans (congrArg _ h)⟩

lemma phase_eq {J : Coeff G} (hJ : Whole G J) (E : Coeff G) {y : Vec d} {z}
    (he : (group G).EquivMod ((raw G).decode z) ((lift G J hJ).toFun y)) :
    e (phase G E z) = e (read G (E+J) (G.inv (base G z))) := by
  have h := base_equiv G (x:=z) (y:=graph G J y) he
  rw [graph,base_pack] at h
  obtain ⟨n,hn⟩ := read_at_graph G hJ (z:=z) (((lift G J hJ).equiv h).trans he.symm)
  rw [phase,hn,← add_assoc,e_int,read_add]

lemma phase_change (E : Coeff G) (u z) :
    phase G E (op G u z) - phase G E z =
    (read G E (G.inv (base G (op G u z))) - read G E (G.inv (base G z))) +
      read G (coeff G u) (G.inv (base G (op G u z))) := by
  simp only [phase,coeff_op,base_op,read_add,read_act,G.inv_prod,G.inv_mul_cancel_right]
  ring

lemma real_change (x y : ℝ) : |(e x).re - (e y).re| ≤ 8 * |x-y| := by
  have h (t : ℝ) : (e t).re = Real.cos (2*Real.pi*t) := by
    rw [e, mul_right_comm,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [h,h]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

#print axioms phase_eq
#print axioms phase_change

end Cyclic.Orders.Nil.Quant
end
