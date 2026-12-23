import OrdersTensorGather

/-! Charge the total upper dimension and bound the
resulting lift at one common power of two. The threshold
for the prime may depend on these numbers, while neither
estimate contains the modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Tube Retraction Wide killed enlarged insertTop)
variable {S} [Fact (Nat.Prime p)] {N b m B t : ℕ}
    {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
    {ω : Fin m → Vec (S.q+S.width)}


def fullLength (n r q : ℕ) := q + 3*(1+3*n)*r + 3*r*probes n r

def finalBits (n u C t : ℕ) := C*t^2+2*n+2*u+12

omit [Fact (Nat.Prime p)] in
lemma final_height {C u : ℕ} (S : Sheet p) (hd : S.q+S.width+m ≤ 2^u) :
    S.radius n + ((S.q+S.width+m:ℕ):ℝ)*2^(C*t^2+(bitsFor n u+4)) ≤
      2^finalBits n u C t := by
  let j := C*t^2+2*n+2*u+10
  have h₀ : S.radius n ≤ 2^j := by
    have hw : (S.width:ℝ) ≤ 2^u := by exact_mod_cast (by omega : S.width ≤ 2^u)
    have he := mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 2^(2*n))
    have hh : (2:ℝ)^(2*n) ≤ 2^u * 2^(2*n) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    apply (add_le_add hh he).trans
    rw [← mul_two,← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by unfold j;omega)
  have h₁ : ((S.q+S.width+m:ℕ):ℝ) * 2^(C*t^2+(bitsFor n u+4)) ≤ 2^j := by
    have hh : ((S.q+S.width+m:ℕ):ℝ) ≤ 2^u := by exact_mod_cast hd
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^(C*t^2+(bitsFor n u+4)))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold j bitsFor;omega)
  apply (add_le_add h₀ h₁).trans
  rw [← mul_two,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by unfold j finalBits;omega)

#print axioms final_height

end Cyclic.Orders.Joint.Response
end
