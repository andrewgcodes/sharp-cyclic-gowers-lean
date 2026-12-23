import SharpCoordChar
import OrdersPeel
import GowersOrthogonality

/-! The digit map need not be injective for a fixed sample.
For a nonzero Fourier frequency, distinct strings give exactly
orthogonal functions of the whole sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

abbrev Strings (B r : ℕ) := Fin r → Fin B

variable {p B r M : ℕ} [Fact (Nat.Prime p)] [NeZero B]

def code (T : Sharp.Grid p r) (c : Strings B r) := ∑ i, ((c i).val : ZMod p) * T i

def mode (k : ZMod p) (c : Strings B r) : Sharp.Grid p r :=
  fun i => k * ((c i).val : ZMod p)

def bias (B : ℕ) [NeZero B] (T : Sharp.Grid p r) (k : ZMod p) :=
  𝔼 c : Strings B r, chi k (code T c)

omit [NeZero B] in
lemma mode_eq (T : Sharp.Grid p r) (c : Strings B r) (k : ZMod p) :
    chi k (code T c) = Sharp.char (mode k c) T := by
  simp only [chi,code,mul_sum,Sharp.char_eq,mode,mul_assoc]

omit [NeZero B] in
lemma mode_injective (hb : B ≤ p) {k : ZMod p} (hk : k ≠ 0) :
    Function.Injective (mode (B:=B) (r:=r) k) := by
  intro c d h
  funext i
  have he : ((c i).val : ZMod p) = ((d i).val : ZMod p) := mul_left_cancel₀ hk (congrFun h i)
  apply Fin.ext
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt ((c i).isLt.trans_le hb),
    ZMod.val_natCast_of_lt ((d i).isLt.trans_le hb)] at hv

lemma digits_second (hb : B ≤ p) {k : ZMod p} (hk : k ≠ 0) (r : ℕ) :
    (𝔼 T : Sharp.Grid p r, ‖bias B T k‖^2) = 1/(B:ℝ)^r := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  have hn (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [hn,bias,mode_eq,conj_expect,expect_mul,mul_expect]
  rw [expect_comm]
  have he (c : Strings B r) : (𝔼 T, 𝔼 d : Strings B r,
      Sharp.char (mode k c) T * conj (Sharp.char (mode k d) T)) = 1/(B:ℂ)^r := by
    rw [expect_comm]
    simp_rw [Sharp.char_orthogonal,(mode_injective hb hk).eq_iff]
    simp [Strings]
  simp_rw [he]
  simp

lemma bias_le (B : ℕ) [NeZero B] (T : Sharp.Grid p r) (k : ZMod p) :
    ‖bias B T k‖ ≤ 1 :=
  (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun _ _ => (norm_chi _ _).le)

theorem digits_first (hb : B ≤ p) {k : ZMod p} (hk : k ≠ 0) {ε : ℝ}
    (he : 0 ≤ ε) (hn : 1/(B:ℝ)^r ≤ ε^2) :
    (𝔼 T : Sharp.Grid p r, ‖bias B T k‖) ≤ ε := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) he
  apply le_trans _ ((digits_second hb hk r).le.trans hn)
  simpa only [one_mul,one_pow,Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq (univ : Finset (Sharp.Grid p r)) (fun _ => (1:ℝ)) (fun T => ‖bias B T k‖)

#print axioms digits_second
#print axioms digits_first
end Cyclic.Orders.Joint.Dilation
end
