import DenomReturnCombine

/-! Linear retention exponent and polynomial size bounds for the return
to the prescribed domain, first on J and then on one section. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}

variable {C D : ℕ}

theorem size_growth {f g h : ℕ → ℕ} (hf : Growth f) (hg : Growth g) (hh : Growth h) :
    Growth (fun n => tagSize (f n) (g n) (h n)) := by
  have one := Growth.const 1
  have two := Growth.const 2
  have h₁ := (hh.add one).mul (Growth.const 16)
  have h₂ := hg.add two
  have ht : Growth (fun n => tagRow (f n) (g n) (h n)) :=
    (hf.add one).add (((h₂.mul hg).add h₁).add h₂)
  have hu := ht.add ((ht.pow 5).add (ht.pow 22))
  exact (((two.add (ht.mul ht)).add hu).add (hf.add one)).add hh

theorem out_growth (C D : ℕ) :
    Growth (fun n => outBits C (n*(D+1)) (n^D)) := by
  have hn := Growth.base
  have h := hn.mul (Growth.const (D+1))
  have hm := hn.pow D
  have hl := (Growth.const 12).mul h
  have hg := hl.add hl
  have h₁ := h.add (Growth.const 1) |>.add hg
  have h₂ := (Growth.const 5).mul h
  have h₃ := Growth.const 2000000
  have hs := ((h₁.mul (Growth.const 8)).add h₂).add (h₃.mul h₂)
  have h₄ := (Growth.const 7).mul hm
  have ht := (h₃.mul hg).add h₄
  have hL := ((hg.pow 700000).add (hg.pow 5000000)).add h₄
  have hZ := (Growth.const 10).mul ((hL.add hL).add (Growth.const 6))
  have hδ := (hL.mul hZ).add (hL.add (hL.add (Growth.const 3)))
  have hv := (((h₂.pow 700000).add (h₂.pow 5000000)).add (Growth.const 1)).add hδ
  have hb := (size_growth hs hv ht).pow C
  simp only [outBits,modelCost,linBits,gapCost,tagBudget,secondLoss,firstLoss,varBits,
    deltaBits,zBits,carryBits,tagCost]
  exact hL.add (hb.add hb)

def densityPower (C D : ℕ) := (10000205*(D+1)+9)*C

theorem loss_bound (hn : 2 ≤ n) : outLoss C (n*(D+1)) ≤ n*densityPower C D := by
  rw [densityPower, ← mul_assoc,outLoss]
  apply Nat.mul_le_mul_right
  unfold secondLoss firstLoss gapCost
  nlinarith only [hn]

theorem growth_both (C D : ℕ) :
    ∃ E, ∀ n, 2 ≤ n → outLoss C (n*(D+1)) ≤ n*E ∧ outBits C (n*(D+1)) (n^D) ≤ n^E := by
  obtain ⟨k,hk⟩ := out_growth C D
  refine ⟨densityPower C D + k,?_⟩
  intro n hn
  exact ⟨(loss_bound hn).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
    (hk n hn).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))⟩

variable [NeZero p] {A : H p j → Prop} {f : H p j → ℝ}

theorem description_mono (h : Strip.Description l m A f) (hl : l ≤ n) :
    Strip.Description n m A f := by
  obtain ⟨g,g',F,T,W,ha,hF,hT,hs⟩ := h
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
  exact ⟨g,g',F,T,W,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity) hh).trans ha,
    hF.trans hh,hT.trans hh,hs⟩

theorem Output.mono (h : Output l m A f) (hl : l ≤ a) (hm : m ≤ b) :
    Output a b A f := by
  obtain ⟨g,hg,ha⟩ := h
  exact ⟨g,hg.mono hm,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hl)).trans ha⟩

theorem statement (rows : Rows) (hs : Strip.Statement) : Statement := by
  obtain ⟨C,hC⟩ := box_theorem rows
  obtain ⟨D,T,hD⟩ := hs
  obtain ⟨E,hE⟩ := growth_both C D
  refine ⟨E,fun n => max (T n) (required (n*(D+1)) (n^D)),?_⟩
  intro n p j _ hn hp ht A f he
  rw [max_lt_iff] at ht
  have h := description_mono (hD hn hp ht.1 A f he)
    (Nat.mul_le_mul_left _ (Nat.le_succ D))
  have hl : 2 ≤ n*(D+1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact (return_description hC hl hp ht.2 h).mono (hE n hn).1 (hE n hn).2

theorem fixed_statement (rows : Rows) (hs : Strip.Statement) : FixedStatement :=
  fixed_of_statement (statement rows hs)

#print axioms statement
#print axioms fixed_statement
end Cyclic.Denom.Return
end
