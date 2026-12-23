import GowersGlue

/-! Dyadic dimension and Lipschitz bookkeeping. The number of seeds is
linear in the number of bits bounding the partition size. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {a j n c C : ℕ}

theorem two_pow_real {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem scale_count (h : a ≤ j) :
    36 * (4 * (2:ℝ)^j * ((2:ℝ)^a)^3)^2 ≤ count (8*j+11) := by
  rw [count_eq]
  have he := two_pow_real (show 2*j+6*a ≤ 8*j by omega)
  rw [pow_add, mul_comm 2 j, mul_comm 6 a, pow_mul, pow_mul] at he
  have h1 : 1 ≤ (2:ℝ)^(8*j) := one_le_pow₀ (by norm_num)
  rw [pow_add _ (8*j) 11]
  linarith only [he,h1]

theorem scale_width (h : a ≤ j) :
    4 / ((((1:ℝ)/2^a)^2/(4*2^j))^2 * count (8*j+11)) ≤ (1/2^a/3)^2 := by
  have hc := count_pos (show 0 < 8*j+11 by omega)
  field_simp
  linarith only [scale_count h]

theorem scale_lip (h : a ≤ j) :
    readoutLip (2^j) (2^j) (((1:ℝ)/2^a)^2/(4*2^j)) ≤ (2:ℝ)^(4*j+6) := by
  have h1 := two_pow_real (show j*2 ≤ 4*j by omega)
  have h2 := two_pow_real (show j*2+a*2 ≤ 4*j by omega)
  rw [pow_mul] at h1
  rw [pow_add,pow_mul,pow_mul] at h2
  unfold readoutLip
  rw [pow_add _ (4*j) 6]
  field_simp
  linarith only [h1,h2,show 0 ≤ (2:ℝ)^(4*j) by positivity]

theorem scale_first (hn : 2 ≤ n) (c a : ℕ) :
    n^c ≤ n^(c+a+1) ∧ n*a+1 ≤ n^(c+a+1) ∧ 2 ≤ n^(c+a+1) := by
  have ht : a+1 ≤ n^(c+a) := (show a+1 ≤ 2^a from Nat.lt_two_pow_self).trans
    ((Nat.pow_le_pow_left hn a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb := Nat.mul_le_mul_left n ht
  rw [Nat.mul_add, Nat.mul_one, ← pow_succ'] at hb
  exact ⟨Nat.pow_le_pow_right (by omega) (by omega),by omega,by omega⟩

theorem scale_second (hn : 2 ≤ n) (h : 0 < c) :
    n^c ≤ (n^c)^15 ∧ 32*(n^c)^15 ≤ n^(c*15+5) ∧ 2 ≤ (n^c)^15 := by
  have he := Nat.pow_le_pow_left hn 5
  norm_num at he
  have h1 : n ≤ n^c := le_self_pow₀ (by omega) h.ne'
  have h2 : n^c ≤ (n^c)^15 := le_self_pow₀ (by omega) (by decide)
  refine ⟨h2,?_,by omega⟩
  rw [pow_add,pow_mul,mul_comm]
  exact Nat.mul_le_mul_left _ he

theorem setup_lip_nn {K : ℝ} (hK : 2 ≤ K) (C j : ℕ) :
    0 ≤ readoutLip (2^j) (2^j) (regularizer K C (2^j)) := by
  have := rate_pos hK (errorExp C)
  unfold regularizer readoutLip
  positivity

theorem descriptor_mono {D D' : DistFn p (d+1) → Prop} {K : ℝ}
    (h : Descriptor p d K C D) (hd : ∀ ρ, D ρ → D' ρ) : Descriptor p d K C D' := by
  intro i n h1 h2 A ξ g₀ hint he hcount
  obtain ⟨U,ρ,ha,hu,hρ,hl⟩ := h i n h1 h2 A ξ g₀ hint he hcount
  exact ⟨U,ρ,ha,hu,hd ρ hρ,hl⟩

omit [NeZero p] in
theorem realizes_mono {D D' : DistFn p (d+1) → Prop} {R : (X p (d+1) → ℝ) → Prop}
    (h : Realizes D' m L R) (hd : ∀ ρ, D ρ → D' ρ) : Realizes D m L R := by
  intro ρ Y B₀ u hρ hu hl
  exact h ρ Y B₀ u (fun i => hd _ (hρ i)) hu hl

#print axioms scale_width
#print axioms scale_lip
end Cyclic.Gowers.Glue
