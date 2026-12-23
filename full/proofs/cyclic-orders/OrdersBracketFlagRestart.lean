import OrdersBracketFlagUniform

/-! Restore the ordinary U-norm by an independent base translate.
The readout is a product of the indicated affine restrictions, with
the parity conjugation made explicit at every factor. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

variable [Fact (Nat.Prime p)]

lemma box_translate (f g : ZMod p → ℂ) (h : X p r) :
    (𝔼 t, box (fun x => f x * g (x+t)) h) = box f h * box g h := by
  have he (x t : ZMod p) (w : Word r) : vertex h x w + t = vertex h (x+t) w := by
    unfold vertex
    abel
  unfold box
  simp only [cube,he,twist_mul,prod_mul_distrib]
  rw [expect_comm,Fintype.expect_mul_expect]
  refine expect_congr rfl fun x _ => ?_
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

lemma joint_translate (hr : 0 < r) {c : ZMod p} (hc : c ≠ 0) (f g : ZMod p → ℂ) :
    ∃ t, joint (fun _ : Fin r => c) f g ≤
      U r (fun x => f x * g (c*(x+t))) ^ (2^r) := by
  have hscale (h : X p r) : box (fun x => g (c*x)) h = box g (fun i => c*h i) := by
    unfold box
    refine Fintype.expect_equiv (Equiv.mulLeft₀ c hc) _ _ fun x => ?_
    simp [cube,vertex,mul_add,mul_sum]
  have he : (𝔼 t, U r (fun x => f x * g (c*(x+t))) ^ (2^r)) =
      joint (fun _ : Fin r => c) f g := by
    have ht : (↑(𝔼 t, U r (fun x => f x * g (c*(x+t))) ^ (2^r)) : ℂ) =
        𝔼 h : X p r, box f h * box g (fun i => c*h i) := by
      simp only [Complex.ofReal_expect,U_pow hr,mixed]
      rw [expect_comm]
      exact expect_congr rfl fun h _ => (box_translate f (fun x => g (c*x)) h).trans
        (congrArg _ (hscale h))
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re ht)
  obtain ⟨t,_,h⟩ := exists_le_of_le_expect univ_nonempty he.ge
  exact ⟨t,h⟩

lemma parity_product (f : ZMod p → ℂ) (g : X p r → ℂ)
    (a : X p r) (v : Fin (copiesDiag r) → ZMod p) (t : ZMod p) :
    U r (fun x => base r f x * translates (line a g) v (commonSlope r*(x+t))) =
    U r (fun x => f x * diagProduct g a (fun j => commonSlope r * t + v j) x) := by
  have h (x : ZMod p) : base r f x * translates (line a g) v (commonSlope r*(x+t)) =
      twist r (f x * diagProduct g a (fun j => commonSlope r * t + v j) x) := by
    have hc (z : ℂ) : twist r (twist r z) = z := by
      unfold twist
      split <;> simp
    simp only [twist_mul,diagProduct,twist_prod,hc,base,translates,line,mul_add,add_assoc]
  rw [funext h]
  by_cases hr : r % 2 = 0
  · simp only [twist,hr,if_true]
  simp only [twist,hr,if_false,U_conj]

end Diag

open Diag

theorem diagonal_restart [Fact (Nat.Prime p)] (hr : 1 ≤ r) (hp : r < p) :
    Restart p r := by
  intro f hf g
  obtain ⟨Ω,ii,nn,a,v,h⟩ := uniform hr hp
  obtain ⟨ω,_,hw⟩ := exists_le_of_le_expect univ_nonempty (h f hf g)
  have hne : (commonSlope r : ZMod p) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (factorial_ne hp))
  obtain ⟨t,ht⟩ := Diag.joint_translate hr hne (base r f) (translates (line (a ω) g) (v ω))
  refine ⟨a ω,fun j => commonSlope r * t + v ω j,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (U_nonneg r _)
    (by positivity : (2:ℕ)^r ≠ 0)).mp
  rw [pow_right_comm,← pow_mul,← parity_product]
  exact hw.trans ht

#print Restart
#print axioms Diag.parity_product
#print axioms diagonal_restart
end Cyclic.Orders.Flag
end
