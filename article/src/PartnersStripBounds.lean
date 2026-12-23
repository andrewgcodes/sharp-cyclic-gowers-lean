import PartnersStripStage
import DenomExactGrowth

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false


open Denom.Exact (Growth)

theorem growth_weight {f : ℕ → ℕ} (h : Growth f) : Growth (fun n => weightBits (f n)) := by
  have hi : Growth (fun n => initial (f n)) :=
    ((((Growth.const 360400).mul h).add (h.pow 700000)).add
      (h.pow 5000000)).add (h.mul (h.pow 1500000))
  have hf : Growth (fun n => fee (initial (f n))) :=
    ((Growth.const 10).mul hi).add ((hi.add (Growth.const 2)).mul hi)
  exact hi.add (((Growth.const 4).mul hi).add
    (hf.add (hf.add ((hf.add (Growth.const 20)).add hf))))

theorem growth_products {f : ℕ → ℕ} (h : Growth f) : Growth (fun n => productBits (f n)) := by
  exact (((h.add (Growth.const 1)).add (h.pow 5000000)).add (h.mul (h.pow 700000))).add
    (((h.add (Growth.const 2)).mul h).add (((Growth.const 2000000).mul h).mul h))

theorem growth_alphabet {f : ℕ → ℕ} (h : Growth f) : Growth (fun n => alphabetArg (f n)) := by
  have hc := (((h.add h).add (Growth.const 6)).add (Growth.const 2)).mul h
  have hs := ((h.add h).add ((h.add h).add (h.add h))).add (hc.add hc)
  exact ((((hs.add (hs.add (Growth.const 20))).add (Growth.const 1)).mul
      (Growth.const (32000+32000))).add (Growth.const 2))

theorem growth_cost (a b : ℕ) : Growth (fun n => cost a (n*b)) := by
  have h := growth_products (growth_weight (Growth.base.mul (Growth.const b)))
  exact h.add ((growth_alphabet h).pow a)

/-- Section 11 and Section 12.1. Only the earlier alphabet proposition
appears as an input. The same absolute C works in the agreement bound,
the size of the palette, the rank and the height. -/
theorem of_alphabet (h : Alphabet) : Statement := by
  obtain ⟨a,θ,hal⟩ := h
  obtain ⟨b,hier⟩ := H6.hierarchy
  obtain ⟨r,hr⟩ := growth_cost a (b+1)
  refine ⟨360400*(b+1)+r,fun n => cut θ (n*(b+1)),?_⟩
  intro n p j _ hn hp ht A f he
  obtain ⟨g,B,F,D,T,ha,hF,hD,hT,_,herr,_,_,_,_,_,hB,hparts,hrow,hpair⟩ :=
    hier (H p j) ℝ A f (2^n) (Short.Lift.power_two hn) he
  have hle : ((2:ℝ)^n)^b ≤ 2^(n*(b+1)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hbase : 2 ≤ n*(b+1) := hn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hb : size (H p j) / 2^(n*(b+1)) ≤ num (fun x => A x ∧ g x = f x) :=
    (div_le_div_of_nonneg_left (size_nonneg _) (by positivity) hle).trans ha
  have hm : Matches (n*(b+1)) B F := by
    intro x y
    obtain ⟨q,hq,hv⟩ := hpair x y
    exact ⟨q,hq,hv.trans hle⟩
  have hstage := stage hal hbase hp ht hb (hF.trans hle) (hD.trans hle) herr hparts
    (fun x => (hB x).trans hle) (fun x => (hT x).trans hle) hrow hm
  apply hstage.mono
  · rw [mul_left_comm 360400]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · exact (hr _ hn).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) (Nat.le_add_left _ _))

#print axioms growth_cost
#print axioms of_alphabet

end Cyclic.Partners.Strip
end
