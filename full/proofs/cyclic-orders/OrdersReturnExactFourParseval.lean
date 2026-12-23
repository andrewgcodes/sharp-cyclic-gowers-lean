import OrdersReturnExactFourPhase
import OrdersReturnProb

/-! There are few rounded frequencies because their characters have
large correlation with one indicator. Each frequency needs a single
center in the quotient, even for unbounded original real slopes. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
namespace RowProof
variable {n m d L l t A p r : ℕ} {X I V : Type}

open Gowers
open scoped ComplexConjugate
variable [NeZero p] {S : ZMod p → Prop} {χ : Fin r → ZMod p}

def ind (S : ZMod p → Prop) (x : ZMod p) : ℂ := if S x then 1 else 0
def peaks (S : ZMod p → Prop) (n : ℕ) :=
  univ.filter fun a => eps (n+1) ≤ ‖hat (ind S) a‖

lemma peak_card (S : ZMod p → Prop) (n : ℕ) : (peaks S n).card ≤ 2^(2*(n+1)) := by
  have hu : ∀ x, ‖ind S x‖ ≤ 1 := by intro x; unfold ind; split <;> simp
  have hh : ∑ _ ∈ peaks S n, eps (n+1)^2 ≤ 1 := by
    apply le_trans _ (spectrum_mass hu)
    refine (sum_le_sum (s := peaks S n) (g := fun a => ‖hat (ind S) a‖^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    exact fun a ha => pow_le_pow_left₀ (eps_pos _).le (mem_filter.mp ha).2 _
  rw [sum_const,nsmul_eq_mul,eps,div_pow,one_pow,mul_one_div,
    div_le_iff₀ (by positivity),one_mul,← pow_mul,Nat.mul_comm] at hh
  exact_mod_cast hh

lemma peak_of_close (hS : eps n ≤ pr S) (a : ZMod p)
    (h : ∀ x, S x → ∀ y, S y → ‖chi a x - chi a y‖ ≤ 1/2) :
    a ∈ peaks S n := by
  obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le hS)
  have hi : (pr S:ℂ) = 𝔼 y, ind S y := by
    rw [pr_expect,Complex.ofReal_expect]
    simp only [ind,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  have hd : ‖(pr S:ℂ)*conj (chi a x) - hat (ind S) a‖ ≤ pr S * (1/2) := by
    rw [hi,Gowers.hat,pr_expect,expect_mul,expect_mul,← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine expect_le_expect fun y _ => ?_
    by_cases hy : S y
    · simpa only [ind,if_pos hy,one_mul,← map_sub,Complex.norm_conj] using h x hx y hy
    · simp [ind,hy]
  have ht := norm_sub_norm_le ((pr S:ℂ)*conj (chi a x)) (hat (ind S) a)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Cube.pr_range S).1,
    Complex.norm_conj,norm_chi,mul_one] at ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Return.eps_add,show eps 1 = 1/2 by norm_num [eps]]
  linarith only [hd,ht,hS]

def rep (χ : Fin r → ZMod p) (a : ZMod p) : Fin r → ℤ :=
  if h : ∃ z, freq χ z = a then Classical.choose h else 0

omit [NeZero p] in
lemma rep_eq (χ : Fin r → ZMod p) (z : Fin r → ℤ) :
    slopeMk χ (embedInt (rep χ (freq χ z))) = slopeMk χ (embedInt z) := by
  have h : ∃ w, freq χ w = freq χ z := ⟨z,rfl⟩
  have he : freq χ (rep χ (freq χ z)) = freq χ z := by
    rw [rep,dif_pos h]; exact Classical.choose_spec h
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff (N := slopePeriod χ) _).mpr
  refine ⟨rep χ (freq χ z) - z,?_,?_⟩
  · simp [embedInt]
  · simp only [Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr he

lemma covered {T : Set (Slope χ)} (S : ZMod p → Prop) (n : ℕ)
    (h : ∀ u ∈ T, ∃ z : Vec r, slopeMk χ z = u ∧ freq χ (rounded z) ∈ peaks S n) :
    HalvingCover T (slopeCell χ 2) (2*(n+1)) := by
  let center := fun a => slopeMk χ (embedInt (rep χ a))
  refine ⟨(peaks S n).image center,card_image_le.trans (peak_card _ _),?_⟩
  intro u hu
  obtain ⟨z,rfl,hz⟩ := h u hu
  refine ⟨_,mem_image_of_mem center hz,z - embedInt (rounded z),?_,?_⟩
  · rw [map_sub,show center _ = _ from rep_eq χ (rounded z)]
  · exact fun i => (floor_error z i).trans (by norm_num)

#print axioms peak_of_close
#print axioms covered
end RowProof
end Cyclic.Orders.NearFour.Exact
end
