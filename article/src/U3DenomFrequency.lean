import U3DenomPlaces

/-! Splitting the ordinary frequency set. The signed input is shifted
once, and one additional generator accounts for the resulting translate. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


def gen (n : ℕ) (W : Fin r → ℕ) (b : Fin r → ZMod p) (j : Fin (dim n W)) :=
  let t := position n W j
  (((2^n:ℕ):ℤ)^t.2.val) • b t.1

omit [NeZero p] in
theorem split_frequency_value (hn : 2 ≤ n) (W : Fin r → ℕ)
    (z : Fin r → ℤ) (hz : ∀ i, (z i).natAbs ≤ W i) (b : Fin r → ZMod p) :
    ∑ j, digits n 1 W z j • gen n W b j =
      ∑ i, (z i + (W i:ℤ)) • b i := by
  let F := fun t : Pos n W =>
    digit (2^n) t.2.val (shifted 1 (W t.1) (z t.1) / 1) •
      ((((2^n:ℕ):ℤ)^t.2.val) • b t.1)
  apply (sum_position n W F).trans
  apply sum_congr rfl
  intro i _
  have hx : (z i).natAbs ≤ 1*W i := by simpa using hz i
  have he := digits_sum (shifted_lt (by decide : 0 < 1) hn hx)
  have hh : (↑(shifted 1 (W i) (z i) / 1) : ℤ) = z i + (W i:ℤ) := by
    rw [Nat.div_one,shifted_cast hx,Nat.cast_one,one_mul]
  rw [← hh,← he,sum_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,mul_smul]

omit [NeZero p] in
theorem frequency_split (hn : 2 ≤ n) {S : Finset (ZMod p)}
    (h : FrequencyInput c n S) :
    ∃ d ≤ (12*c+1)*n, ∃ γ : Fin d → ZMod p, ∃ T ⊆ S,
      len S / 2^((12*c+1)*n) ≤ len T ∧ ∀ x ∈ T, InBox n γ x := by
  obtain ⟨r,hr,D,hD,W,z,C,b,hd,hw,hz,he⟩ := h
  let a := C - ∑ i, (W i:ℤ) • b i
  let γ : Fin (dim n W + 1) → ZMod p := Fin.cons a (gen n W b)
  have hm := dim_le hn hr W hw
  have hcn : c*n ≤ (12*c+1)*n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨dim n W + 1,by rw [add_mul,mul_assoc]; omega,γ,D,hD,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (Cube.len_nonneg S) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hcn)).trans hd
  · intro x hx
    let u : Fin (dim n W + 1) → ℤ := Fin.cons 1 (digits n 1 W (z x))
    refine ⟨u,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      simp only [u,Fin.cons_zero,Fin.cons_succ]
      exact ⟨Nat.one_le_two_pow,digits_bound n 1 W (z x)⟩
    · rw [Fin.sum_univ_succ]
      simp only [u,γ,Fin.cons_zero,Fin.cons_succ,one_smul]
      rw [split_frequency_value hn W _ (hz x hx)]
      simp only [a,add_smul,sum_add_distrib]
      exact (he x hx).trans (by abel)

theorem frequency_theorem (stage : FrequencyStage) : FrequencyTheorem := by
  intro a
  obtain ⟨b,θ,hb⟩ := stage a
  refine ⟨12*b+1,θ,?_⟩
  intro n p _ hn hp ht S hs hd hm
  obtain ⟨d,h₁,γ,T,h₂,h₃,h₄⟩ := frequency_split hn (hb hn hp ht S hs hd hm)
  refine ⟨d,h₁,γ,T,h₂,h₃,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := h₄ x hx
  exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by omega))),he⟩

#print axioms frequency_split
#print axioms frequency_theorem
end Cyclic.U3.Denom
end
