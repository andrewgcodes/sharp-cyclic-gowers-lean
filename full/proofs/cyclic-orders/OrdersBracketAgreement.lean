import OrdersBracketCoefficients

/-! The numerator in the circle lift can even be an ordinary integral
polynomial: integer combinations of products of falling factorials,
without the factorial divisors. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

open Multi

def fallingMon (r : A b) (n : I b) : ℤ := ∏ i, fall 1 (n i) (r i)

lemma falling_factor (r : A b) (hr : wt r ≤ s) :
    ∃ t : ℤ, ∀ n : I b,
      (s.factorial:ℝ)^b * Bin.mon r (atZ n) = (t * fallingMon r n : ℤ) := by
  have h (i : Fin b) : (r i).factorial ∣ s.factorial :=
    Nat.factorial_dvd_factorial ((single_le_sum (f := r)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hr)
  choose m hm using h
  refine ⟨∏ i, (m i : ℤ),fun n => ?_⟩
  have hpow : (s.factorial:ℝ)^b = ∏ _ : Fin b, (s.factorial:ℝ) := by simp
  rw [hpow,Bin.mon,← Finset.prod_mul_distrib,fallingMon,← Finset.prod_mul_distrib,
    Int.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [Int.cast_mul,fall_cast 1 (n i) (n i) (by simp),hm i]
  simp only [atZ,Nat.cast_mul,Int.cast_natCast,Int.cast_one,one_pow,one_mul]
  ring

lemma Expansion.lattice {q : Vec b → ℝ} {D : ℝ} (he : Expansion s D q) (n : I b) :
    ∃ z : ℤ, D * q (atZ n) = z := by
  obtain ⟨c,hc,_,hi⟩ := he
  choose z hz using hi
  choose y hy using fun i : Bin.Index (flat b s) =>
    mon_integral i.val (x := atZ n) (fun j => ⟨n j,rfl⟩)
  refine ⟨∑ i, z i * y i,?_⟩
  rw [hc,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,hz,hy,Int.cast_mul]

lemma Expansion.numerator {q : Vec b → ℝ} {D : ℝ} (he : Expansion s D q) :
    ∃ u : Bin.Index (flat b s) → ℤ, (∀ i, s < wt i.val → u i = 0) ∧
      ∀ n : I b, (s.factorial:ℝ)^b * (D * q (atZ n)) =
        ((∑ i, u i * fallingMon i.val n : ℤ) : ℝ) := by
  obtain ⟨c,hc,ho,hi⟩ := he
  have h (i : Bin.Index (flat b s)) :
      ∃ z : ℤ, (s < wt i.val → z = 0) ∧ ∀ n : I b,
        (s.factorial:ℝ)^b * (D * (c i * Bin.mon i.val (atZ n))) =
          (z * fallingMon i.val n : ℤ) := by
    by_cases hw : s < wt i.val
    · exact ⟨0,fun _ => rfl,by simp [ho i hw]⟩
    obtain ⟨t,ht⟩ := falling_factor i.val (le_of_not_gt hw)
    obtain ⟨z,hz⟩ := hi i
    refine ⟨z*t,fun h => (hw h).elim,fun n => ?_⟩
    rw [← mul_assoc D,hz,mul_left_comm,ht,← Int.cast_mul,mul_assoc]
  choose u hu he using h
  refine ⟨u,hu,fun n => ?_⟩
  rw [hc,Finset.mul_sum,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ => he i n

theorem integral_polynomial [Fact (Nat.Prime p)]
    {v : Domain p a b → ℝ} (hp : s < p) (hs : 1 ≤ s)
    (hv : ∀ c : Params (s+1) (Domain p a b), ∃ j : ℤ, alt (fun t => v (slot t c)) = j)
    (hv₀ : v 0 = 0) :
    ∃ q : Vec b → ℝ, (poly b).deg s q ∧ q 0 = 0 ∧
      (∀ n, ∃ z : ℤ, q (atZ n) - v (fun i => (n i : ZMod (p^a))) = z) ∧
      ∃ c : Bin.Index (flat b s) → ℤ, (∀ i, s < wt i.val → c i = 0) ∧
        ∀ n : I b, (p:ℝ)^a * q (atZ n) =
          ((∑ i, c i * fallingMon i.val n : ℤ) : ℝ) := by
  obtain ⟨q,hq,h₀,hv',he⟩ := scalar_coefficients hp hs hv hv₀
  have hc := ((Fact.out : Nat.Prime p).coprime_factorial_of_lt hp).pow_left a
  obtain ⟨u,t,ht⟩ := (hc.pow_right b).isCoprime
  have ht' : (u:ℝ)*p^a + t * (s.factorial:ℝ)^b = 1 := by exact_mod_cast ht
  let M := (t:ℝ) * (s.factorial:ℝ)^b
  refine ⟨fun x => M * q x,(poly b).scale M hq,by simp [h₀],fun n => ?_,?_⟩
  · obtain ⟨z,hz⟩ := hv' n
    obtain ⟨y,hy⟩ := he.lattice n
    refine ⟨z-u*y,?_⟩
    rw [Int.cast_sub,Int.cast_mul,← hz,← hy]
    unfold M
    linear_combination q (atZ n) * ht'
  obtain ⟨c,hc₀,hc'⟩ := he.numerator
  refine ⟨fun i => t*c i,fun i h => by simp [hc₀ i h],fun n => ?_⟩
  have ho : (∑ i, t*c i * fallingMon i.val n) = t * ∑ i, c i * fallingMon i.val n := by
    simp only [Finset.mul_sum,mul_assoc]
  rw [ho,Int.cast_mul,← hc']
  unfold M
  ring

#print axioms falling_factor
#print axioms Expansion.numerator
#print axioms integral_polynomial
end Cyclic.Orders.Agreement.Vertical
end
