import OrdersGateFunctionals

/-! After removing just the short components, the remaining
representative has controlled size on every given word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

namespace Frame
variable (P : Frame B r a)

def short := univ.filter (fun i => ‖realZ (P.v i)‖ ≤ (2:ℝ)^(2*a+4))
def long := P.shortᶜ

def remainder (x : Vec d) :=
  x - ∑ i ∈ P.short, P.c x i • realZ (P.v i)

theorem split (z : Z d) :
    P.remainder (realZ z) = P.transverse z +
      ∑ i ∈ P.long, P.c (realZ z) i • realZ (P.v i) := by
  rw [remainder,transverse,AddMonoidHom.mk'_apply,
    ← sum_add_sum_compl P.short (fun i => P.c (realZ z) i • realZ (P.v i))]
  unfold long
  abel

lemma small_on_long (i : Fin r) (hi : i ∈ P.long) {x : Vec d} (hx : ‖x‖ ≤ (2:ℝ)^a) :
    |P.c x i| ≤ 1/16 := by
  have h : (2:ℝ)^(2*a+4) < ‖realZ (P.v i)‖ := by
    simpa [long,short] using hi
  refine le_of_mul_le_mul_right ?_ ((by positivity : (0:ℝ)<2^(2*a+4)).trans h)
  apply (P.bound i x).trans
  apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^a)).trans
  rw [pow_add,mul_comm 2 a,pow_mul] at h
  linarith only [h]

theorem norm_remainder (hr : r ≤ 2^a) {x : Vec d} (hx : ‖x‖ ≤ (2:ℝ)^a) :
    ‖P.remainder x‖ ≤ (2:ℝ)^(3*a+1) := by
  have ht : (P.short.card:ℝ) ≤ 2^a := by
    exact_mod_cast (card_le_univ P.short).trans ((Fintype.card_fin _).le.trans hr)
  have h (i) (_ : i ∈ P.short) :
      ‖P.c x i • realZ (P.v i)‖ ≤ (2:ℝ)^a*2^a := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (P.bound _ x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  refine (norm_sub_le _ _).trans (add_le_add hx
    ((norm_sum_le _ _).trans (sum_le_sum h)) |>.trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm 3 a,pow_mul]
  have h₀ : (2:ℝ)^a ≤ ((2:ℝ)^a)^3 := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  linarith only [h₀,mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^a*2^a)]

#print axioms split
#print axioms small_on_long
#print axioms norm_remainder
end Frame
end Cyclic.Orders.Joint.Gate
end
