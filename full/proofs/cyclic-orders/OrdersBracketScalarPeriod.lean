import OrdersBracketCircle

/-! The smaller cover of exponent a*(e+1). For a circle polynomial
the normalized lift has values in p^(-a)ℤ. On each radial line one
forward difference reduces degree, and the initial first difference
is recovered from the value at p^a by Newton interpolation. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

open Nil.Period

theorem scaled_coeff [Fact (Nat.Prime p)] {f : ℝ → ℝ}
    (hp : k < p) (hf : uni.deg k f)
    (h : ∀ j : ℕ, ∃ z : ℤ, f (j + (p:ℝ)^a) - f j = z)
    (m : ℕ) (hm : m+1 ≤ k) : ∃ z : ℤ, (p:ℝ)^a * coeff f (m+1) = z := by
  induction k generalizing f m with
  | zero => omega
  | succ k ih =>
    have hδ (j : ℕ) : ∃ z : ℤ, delta f (j + (p:ℝ)^a) - delta f j = z := by
      obtain ⟨x,hx⟩ := h (j+1)
      obtain ⟨y,hy⟩ := h j
      rw [Nat.cast_succ] at hx
      refine ⟨x-y,?_⟩
      rw [delta,delta,Int.cast_sub,← hx,← hy,add_right_comm (j:ℝ) ((p:ℝ)^a)]
      ring
    have ht (i : ℕ) (hi : i+1 ≤ k) : ∃ z : ℤ, (p:ℝ)^a * coeff f (i+2) = z :=
      ih (by omega) (f := delta f) (degree_diff hf 1) hδ i hi
    cases m with
    | succ m => exact ht m (by omega)
    | zero =>
      have hterm (i : Fin k) : ∃ z : ℤ,
          coeff f (i.val+2) * bin (i.val+2) ((p:ℝ)^a) = z := by
        obtain ⟨x,hx⟩ := ht i.val i.isLt
        have hc := ((Fact.out : Nat.Prime p).coprime_factorial_of_lt
          (show i.val+2 < p by omega)).pow_left a
        obtain ⟨y,hy⟩ := bin_multiple hc (by omega) ((p:ℤ)^a) (by simp)
        rw [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] at hy
        refine ⟨x*y,?_⟩
        rw [hy,Int.cast_mul,← hx]
        ring
      choose z hz using hterm
      obtain ⟨x,hx⟩ := h 0
      rw [Nat.cast_zero,zero_add] at hx
      have he := congrFun (newton hf) ((p:ℝ)^a)
      rw [curve,Fin.sum_univ_succ,Fin.sum_univ_succ] at he
      simp only [Fin.val_succ,Fin.val_zero,bin_zero,mul_one,Nat.zero_add,bin_one] at he
      have hz' : (∑ i : Fin k, coeff f (i.val+2) * bin (i.val+2) ((p:ℝ)^a)) =
          ((∑ i, z i : ℤ) : ℝ) := by simp only [hz,Int.cast_sum]
      rw [hz',show coeff f 0 = f 0 from rfl] at he
      refine ⟨x - ∑ i, z i,?_⟩
      rw [Int.cast_sub,← hx,← he]
      ring

theorem scaled_line [Fact (Nat.Prime p)] (hp : k < p)
    {f : ℤ → ℝ} (hf : curveGrading.deg k f) (h₀ : ∃ z : ℤ, f 0 = z)
    (h : ∀ j : ℤ, ∃ z : ℤ, f (j + (p:ℤ)^a) - f j = z) :
    ∃ z : ℤ, (p:ℝ)^a * f 1 = z := by
  obtain ⟨P,hP,hF⟩ := hf
  let F : ℝ → ℝ := fun t => P.eval t
  have hdeg : uni.deg k F := ⟨P,hP,fun _ => rfl⟩
  obtain ⟨x,hx⟩ := h₀
  rw [hF,Int.cast_zero] at hx
  rw [hF,Int.cast_one]
  change (∃ z : ℤ, (p:ℝ)^a * F 1 = z)
  change F 0 = x at hx
  by_cases hk : k = 0
  · subst k
    exact ⟨(p:ℤ)^a*x, by rw [uni_constant hdeg 1 0,hx]; simp⟩
  have hh (j : ℕ) : ∃ z : ℤ, F (j + (p:ℝ)^a) - F j = z := by
    simpa only [F,hF,Int.cast_add,Int.cast_natCast,Int.cast_pow] using h j
  obtain ⟨y,hy⟩ := scaled_coeff hp hdeg hh 0 (by omega)
  change (p:ℝ)^a * (F (0+1) - F 0) = y at hy
  rw [zero_add,hx] at hy
  refine ⟨y + (p:ℤ)^a*x,?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hy]
  ring

variable {G : Model d} {g : (Fin b → ℤ) → Vec d} {l : (Fin b → ℤ) → ℝ}
  {v : Domain p a b → ℝ}

theorem scalar_denom [Fact (Nat.Prime p)] (hs : s < p)
    (hl : ∀ x n, curveGrading.deg s (fun t : ℤ => l (x + t • n)))
    (he : ∀ n, ∃ z : ℤ, l n - v (fun i => (n i : ZMod (p^a))) = z)
    (hv : v 0 = 0) (n : Fin b → ℤ) :
    ∃ z : ℤ, (p:ℝ)^a * l n = z := by
  have hr : curveGrading.deg s (fun t : ℤ => l (t • n)) := by simpa using hl 0 n
  have hi : ∃ z : ℤ, l ((0:ℤ) • n) = z := by
    have hz : (fun i => ((0 : Fin b → ℤ) i : ZMod (p^a))) = 0 := by ext; simp
    simpa only [zero_smul,hz,hv,sub_zero] using he 0
  have hd (j : ℤ) : ∃ z : ℤ, l ((j+(p:ℤ)^a) • n) - l (j • n) = z := by
    obtain ⟨x,hx⟩ := he ((j+(p:ℤ)^a) • n)
    obtain ⟨y,hy⟩ := he (j • n)
    have hg : (fun i => (((j+(p:ℤ)^a) • n) i : ZMod (p^a))) =
        (fun i => ((j • n) i : ZMod (p^a))) := by
      rw [add_smul,int_pow_smul]
      funext i
      rw [Pi.add_apply,Int.cast_add]
      have ht := congrFun (reduce_multiple (p^a) n) i
      rw [show (((p^a:ℕ) • n) i : ZMod (p^a)) = 0 from ht,add_zero]
    refine ⟨x-y,?_⟩
    rw [Int.cast_sub,← hx,← hy,hg,sub_sub_sub_cancel_right]
  simpa using scaled_line hs hr hi hd

theorem sharp_period [Fact (Nat.Prime p)] (hp : G.step < p) (hs : s < p)
    (hg : ∀ n, G.Curve (fun t : ℤ => g (t • n)))
    (hgi : ∀ n, integral (g ((p^a : ℕ) • n)))
    (hl : ∀ x n, curveGrading.deg s (fun t : ℤ => l (x + t • n)))
    (he : ∀ n, ∃ z : ℤ, l n - v (fun i => (n i : ZMod (p^a))) = z)
    (hv : v 0 = 0)
    (n m : Fin b → ℤ) (Q : Bin.Index G) {z : Vec d} (hz : integral z) :
    ∃ j : ℤ, (l (n + (p^(a*(G.step+1)) : ℕ) • m) - l n) *
      Bin.mon Q.val (G.mul z (G.inv (g n))) = j := by
  obtain ⟨y,hy⟩ := translated hp hg hgi n Q hz
  obtain ⟨x,hx⟩ := increment hs (curveGrading.scale ((p:ℝ)^a) (hl n m))
    (fun t => scalar_denom hs hl he hv (n + t • m)) (a*(G.step+1))
  simp only [int_pow_smul,zero_smul,add_zero] at hx
  have hn : (p:ℝ)^a ≠ 0 := pow_ne_zero a (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  refine ⟨x*y,?_⟩
  apply mul_left_cancel₀ hn
  rw [Int.cast_mul,← hy,← mul_assoc,mul_sub,hx,Nat.mul_succ a G.step,pow_add]
  ring

#print axioms scaled_coeff
#print axioms scaled_line
#print axioms scalar_denom
#print axioms sharp_period
end Cyclic.Orders.Agreement.Vertical
end
