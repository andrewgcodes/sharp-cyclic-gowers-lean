import U3DenomAffine
import U3DenomFrequency

/-! Both conclusions of Section 3 from the initial coordinates.
The density and doubling estimates use the same absolute exponent. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


theorem density_cost {X Y p : ℝ} (hp : 0 ≤ p) (hr : r ≤ c*n)
    (hx : p / 2^(c*n) ≤ X) (hy : X ≤ 4^r * Y) :
    p / 2^((12*c+1)*n) ≤ Y := by
  have h : c*n+2*r ≤ (12*c+1)*n := by rw [add_mul,mul_assoc]; omega
  have ht := hx.trans hy
  rw [div_le_iff₀ (by positivity)] at ht
  apply (div_le_div_of_nonneg_left hp (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)).trans
  rw [pow_add,pow_mul (2:ℝ) 2 r,show (2:ℝ)^2 = 4 by norm_num,div_le_iff₀ (by positivity)]
  convert ht using 1
  ring

theorem double_cost {D T : Finset (ZMod p)} (hr : r ≤ c*n) (hT : T ⊆ D)
    (ht : len D ≤ 4^r * len T) (W : Fin r → ℕ) (hw : dim n W ≤ 3*(c*n))
    (z : ZMod p → Fin r → ℤ) (hz : ∀ x ∈ D, ∀ i, (z x i).natAbs ≤ p*W i)
    (hg : len (graph D z + graph D z) ≤ 2^(c*n)*len D) :
    let v := fun x => digits n p W (z x)
    len (graph T v + graph T v) ≤ 2^((12*c+1)*n)*len T := by
  have h : c*n+2*r+2*dim n W ≤ (12*c+1)*n := by rw [add_mul,mul_assoc]; omega
  intro v
  apply (graph_doubling n hT W z hz).trans
  calc
    _ ≤ (2^(c*n)*(4^r*len T))*4^(dim n W) := mul_le_mul_of_nonneg_right
      (hg.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
    _ = 2^(c*n+2*r+2*dim n W)*len T := by
      rw [pow_add,pow_add,pow_mul (2:ℝ) 2,pow_mul (2:ℝ) 2,
        show (2:ℝ)^2 = 4 by norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (Cube.len_nonneg _)

theorem graph_split (hn : 2 ≤ n) {A : Finset (ZMod p)} {ξ : ZMod p → ZMod p}
    (h : GraphInput c n A ξ) : Graph (12*c+1) n A ξ := by
  obtain ⟨r,hr,D,hD,W,z,u,v,C,α,hd,hw,hg,hz,hres,he⟩ := h
  obtain ⟨T,hT,ht,lo,hlo⟩ := affine_quarter n W u v D
  have hm := dim_le hn hr W hw
  have hdim : dim n W ≤ (12*c+1)*n := by rw [add_mul,mul_assoc]; omega
  have hv : n * dim n W ≤ (12*c+1)*n^2 :=
    (Nat.mul_le_mul_left _ hdim).trans_eq (by ring)
  refine ⟨dim n W,hdim,T,hT.trans hD,fun x => digits n p W (z x),
    C/p - ∑ i, α i * W i,coeff n W α,low n W u,slope n W v,lo,
    density_cost (Nat.cast_nonneg _) hr hd ht,
    (digits_count n T W z).trans (pow_le_pow_right₀ (by norm_num) hv),
    double_cost hr hT ht W hm z hz hg,fun x _ => digits_bound _ _ _ _,hlo,?_⟩
  intro x hx
  rw [he x (hT hx)]
  exact readout hn W u v α (z x) x (hz x (hT hx)) (hres x (hT hx)) C

theorem graph_theorem (stage : GraphStage) : GraphTheorem := by
  intro a
  obtain ⟨b,θ,hb⟩ := stage a
  refine ⟨12*b+1,θ,?_⟩
  intro n p _ hn hp ht A ξ hd hg
  exact graph_split hn (hb hn hp ht A ξ hd hg)

#print axioms graph_split
#print axioms graph_theorem
#print axioms frequency_theorem

end Cyclic.U3.Denom
end
