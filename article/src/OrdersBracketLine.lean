import OrdersBracketBinDenom

/-! Integer-valued line restrictions. Finiteness of the polynomial
degree permits Newton interpolation, with exact prime-power control
at rational inputs and on long integer increments. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

open Nil.Period

theorem interpolated [Fact (Nat.Prime p)] (hp : k < p)
    {f : ℝ → ℝ} (hf : uni.deg k f) (hi : ∀ j : ℕ, ∃ z : ℤ, f j = z)
    (a : ℕ) (u : ℤ) :
    ∃ z : ℤ, (p:ℝ)^(a*k) * f (u/(p:ℝ)^a) = z := by
  have hterm (i : Fin (k+1)) : ∃ z : ℤ,
      (p:ℝ)^(a*k) * (coeff f i * bin i (u/(p:ℝ)^a)) = z := by
    have hl : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    obtain ⟨x,hx⟩ := coeff_int hi i
    obtain ⟨y,hy⟩ := bin_primary (hl.trans_lt hp) a u
    refine ⟨(p:ℤ)^(a*(k-i.val))*x*y,?_⟩
    rw [hx,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hy,
      show a*k = a*(k-i.val)+a*i.val by rw [← Nat.mul_add,Nat.sub_add_cancel hl],pow_add]
    ring
  choose z hz using hterm
  refine ⟨∑ i, z i,?_⟩
  have he := congrFun (newton hf) (u/(p:ℝ)^a)
  rw [← he,curve,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ => hz i

theorem cleared_line [Fact (Nat.Prime p)] (hp : k < p)
    {f : ℤ → ℝ} (hf : curveGrading.deg k f)
    (hi : ∀ j : ℤ, ∃ z : ℤ, f ((p:ℤ)^a * j) = z) (u : ℤ) :
    ∃ z : ℤ, (p:ℝ)^(a*k) * f u = z := by
  obtain ⟨P,hP,hF⟩ := hf
  let F : ℝ → ℝ := fun t => P.eval ((p:ℝ)^a * t)
  have hdeg : uni.deg k F := uni.eval (uni.scale ((p:ℝ)^a) uni_id) P hP
  have hint (j : ℕ) : ∃ z : ℤ, F j = z := by
    simpa only [F,hF,Int.cast_mul,Int.cast_natCast,Int.cast_pow] using hi j
  have hn : (p:ℝ)^a ≠ 0 :=
    pow_ne_zero a (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  rw [hF]
  simpa only [F,mul_div_cancel₀ _ hn] using interpolated hp hdeg hint a u

theorem increment [Fact (Nat.Prime p)] (hp : k < p)
    {f : ℤ → ℝ} (hf : curveGrading.deg k f) (hi : ∀ j, ∃ z : ℤ, f j = z)
    (b : ℕ) : ∃ z : ℤ, f ((p:ℤ)^b) - f 0 = (p:ℝ)^b * z := by
  obtain ⟨P,hP,hF⟩ := hf
  let F : ℝ → ℝ := fun t => P.eval t
  have hdeg : uni.deg k F := ⟨P,hP,fun _ => rfl⟩
  have hint (j : ℕ) : ∃ z : ℤ, F j = z := by
    simpa only [F,hF,Int.cast_natCast] using hi j
  let u : ℤ := (p:ℤ)^b
  have hterm (i : Fin (k+1)) : ∃ z : ℤ,
      coeff F i * bin i u - coeff F i * bin i 0 = (p:ℝ)^b * z := by
    obtain ⟨x,hx⟩ := coeff_int hint i
    by_cases hi : i.val = 0
    · exact ⟨0,by simp [hi]⟩
    have hc := ((Fact.out : Nat.Prime p).coprime_factorial_of_lt
      ((Nat.le_of_lt_succ i.isLt).trans_lt hp)).pow_left b
    obtain ⟨y,hy⟩ := bin_multiple hc (by omega) u (by simp [u])
    have h₀ : bin i 0 = 0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hj,bin_at_zero]
    refine ⟨x*y,?_⟩
    rw [hx,h₀,hy,Nat.cast_pow,Int.cast_mul]
    ring
  choose z hz using hterm
  refine ⟨∑ i, z i,?_⟩
  rw [hF,hF,Int.cast_zero]
  change F u - F 0 = _
  rw [← congrFun (newton hdeg) (u:ℝ),← congrFun (newton hdeg) 0,curve,curve,
    ← sum_sub_distrib,Int.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => hz i

#print axioms interpolated
#print axioms cleared_line
#print axioms increment
end Cyclic.Orders.Agreement.Vertical
end
