import U3GowersAverage
import U3CoordTest

/-! A common linear orbit for the mixture, restricted to an arbitrary
affine line. The variation of the probability vector is charged only once. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

variable {ι : Type} {d m r k : ℕ}

def clock (γ : Fin d → ZMod p) : H d :=
  ⟨fun i => ((γ i).val:ℝ) / p, 0, 0⟩

theorem linear_clock (γ : Fin d → ZMod p) : H.Linear p (clock γ) := by
  have hn : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  refine ⟨fun i => ⟨(γ i).val,?_⟩,fun i => ⟨0,?_⟩,fun i => ⟨0,?_⟩⟩
  · rw [H.pow_s]
    change (p:ℝ)*(((γ i).val:ℝ)/p) = _
    rw [mul_comm, div_mul_cancel₀ _ hn]; simp
  · rw [H.pow_t]; simp [clock]
  · rw [H.pow_z]; simp [clock]

theorem read_clock (γ : Fin d → ZMod p) (i : Fin d) (t : ZMod p) :
    e (((clock γ).orbit t).s i) = chi (γ i) t := by
  simp only [H.orbit,H.pow_s,clock,chi_val]
  congr 1
  ring

theorem clock_dist (γ : Fin d → ZMod p) (a u x y : ZMod p) (i : Fin d) :
    ‖chi (γ i) (a+x*u) - chi (γ i) (a+y*u)‖ ≤
      8 * H.dist ((clock (fun i => γ i*u)).orbit x) ((clock (fun i => γ i*u)).orbit y) := by
  have he (t : ZMod p) : chi (γ i) (a+t*u) = chi (γ i) a * chi (γ i*u) t := by
    rw [chi_add]
    congr 1
    unfold chi
    rw [mul_comm t u,mul_assoc]
  rw [he,he,← mul_sub,norm_mul,norm_chi,one_mul]
  have hh := (H.circle i).2 ((clock (fun i => γ i*u)).orbit x) ((clock (fun i => γ i*u)).orbit y)
  simpa only [read_clock] using hh

theorem vary {s : Finset ι} {w v : ι → ℝ} {B C : ι → ℂ} {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hv : ∑ i ∈ s, |w i - v i| ≤ a)
    (hc : ∀ i, ‖C i‖ ≤ 1) (hb : ∀ i, ‖B i - C i‖ ≤ b) :
    ‖(∑ i ∈ s, (w i : ℂ) * B i) - ∑ i ∈ s, (v i : ℂ) * C i‖ ≤ a + b := by
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  have ht : ∑ i ∈ s, (|w i - v i| + w i * b) ≤ a+b := by
    rw [sum_add_distrib,← sum_mul,h1,one_mul]
    exact add_le_add hv le_rfl
  apply le_trans _ ht
  refine sum_le_sum fun i _ => ?_
  rw [show (w i : ℂ)*B i - ↑(v i)*C i = (↑(w i - v i):ℂ)*C i + ↑(w i)*(B i-C i)
    by push_cast; ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (hw i)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hc _))
    (mul_le_mul_of_nonneg_left (hb _) (hw _))

theorem real_diff (z w : ℂ) : ‖(↑z.re:ℂ)-↑w.re‖ ≤ ‖z-w‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem pair_line {B : ι → ZMod p → ZMod p → ℂ} (hB : Guess.Common m B)
    (b a u y v : ZMod p) :
    ∃ j ≤ m+m, ∃ g : H j, g.Linear p ∧ ∃ F : ι → H j → ℂ,
      (∀ i, H.Decoder 1 (2^m + 2^m) (F i)) ∧
      ∀ i t, F i (g.orbit t) = pairTerm (B i (a+t*u)) b (y+t*v) := by
  obtain ⟨j₁,hj₁,g₁,hg₁,F₁,hF₁,he₁⟩ := hB a u (y+b) v
  obtain ⟨j₂,hj₂,g₂,hg₂,F₂,hF₂,he₂⟩ := hB a u b 0
  refine ⟨j₁+j₂,Nat.add_le_add hj₁ hj₂,_,hg₁.append hg₂,
    fun i x => F₁ i (H.left x) * conj (F₂ i (H.right x)),
    fun i => (hF₁ i).prod (hF₂ i).conj (by positivity) (by positivity),?_⟩
  intro i t
  have he := congrArg₂ (fun z w => z * conj w) (he₁ i t) (he₂ i t)
  simpa only [H.orbit,H.left_pow,H.right_pow,H.left_append,H.right_append,pairTerm,
    mul_zero,add_zero,add_right_comm y b] using he

theorem lip_bound (r m : ℕ) :
    Real.sqrt 2 * (2^r*8 + (2^m + 2^m)) ≤ (2:ℝ)^(r + (m+m) + 5) := by
  have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  have hr := two_mono (show r ≤ r+(m+m) by omega)
  have hm := two_mono (show m ≤ r+(m+m) by omega)
  rw [pow_add _ (r+(m+m))]
  linarith only [hr, hm, show 0 ≤ (2:ℝ)^(r+(m+m)) by positivity]

theorem mix_line {V : Type} [AddCommGroup V] [DecidableEq V]
    {D : Finset (ZMod p)} {label : ZMod p → V}
    {γ : Fin d → ZMod p} {ν : ZMod p → V → ℝ} {B : V → ZMod p → ZMod p → ℂ}
    (hν : Predict.Good r D label γ ν) (hd : d ≤ r)
    (hb : ∀ i a y, ‖B i a y‖ ≤ 1) (hB : Guess.Common m B) (b a u y v : ZMod p) :
    Test (r+(m+m)) (2^(r+(m+m)+5))
      (fun t => (↑(realMix (D.image label) ν B b (a+t*u) (y+t*v)) : ℂ)) := by
  obtain ⟨hw,ht,_,hl⟩ := hν
  obtain ⟨j,hj,g,hg,F,hF,he⟩ := pair_line hB b a u y v
  let g₀ := clock (fun i => γ i*u)
  let G := g₀.append g
  let Y := fun t => (↑(realMix (D.image label) ν B b (a+t*u) (y+t*v)) : ℂ)
  have hy (x : ZMod p) : ‖Y x‖ ≤ 1 := by
    rw [show Y x = _ from rfl, Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (mix_unit hw ht hb _ _ _)
  have hx (x z : ZMod p) :
      ‖Y x-Y z‖ ≤ (2^r*8 + (2^m+2^m)) * H.dist (G.orbit x) (G.orbit z) := by
    let R := H.dist (G.orbit x) (G.orbit z)
    have h₁ : H.dist (g₀.orbit x) (g₀.orbit z) ≤ R := by
      simpa only [R,G,H.orbit,H.left_pow,H.left_append] using
        H.dist_left (d := d) (e := j) (G.orbit x) (G.orbit z)
    have h₂ : H.dist (g.orbit x) (g.orbit z) ≤ R := by
      simpa only [R,G,H.orbit,H.right_pow,H.right_append] using
        H.dist_right (d := d) (e := j) (G.orbit x) (G.orbit z)
    have hw' := hl (a+x*u) (a+z*u) (8*R) (mul_nonneg (by norm_num) (H.dist_nonneg _ _))
      (fun i => (clock_dist γ a u x z i).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
    apply le_trans (real_diff _ _)
    unfold mix
    rw [add_mul, mul_assoc]
    refine vary (hw _) (ht _) hw' (fun i => pair_bound (hb i _) _ _) ?_
    intro i
    rw [← he, ← he]
    exact ((hF i).2 _ _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  obtain ⟨F',hF',he'⟩ := H.extend_decoder (G.orbit (N := p)) Y (by positivity) hy hx
  exact ⟨_,Nat.add_le_add hd hj,G,(linear_clock _).append hg,F',
    hF'.mono le_rfl (lip_bound _ _),he'⟩

#print axioms mix_line
end Cyclic.U3.Analytic
