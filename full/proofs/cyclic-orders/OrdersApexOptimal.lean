import OrdersGoals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A uniform dimension budget and its optimal real exponent in the
class of periodic linear tests. The lower direction permits arbitrary
positive correlation and finite Lipschitz bounds at each threshold. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Filter
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {s : ℕ}

def Budget (s : ℕ) (δ D B η : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
    ∃ d : ℕ, (d:ℝ) ≤ D ∧ ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
      ∃ g : G.Point, g^N ∈ G.lattice ∧ ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B ∧
        (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
        η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖

def OptimalDimension (s : ℕ) : Prop :=
  ∃ (c : ℝ) (C : ℕ) (B : ℝ → ℝ), 0 < c ∧ 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
    ∀ δ : ℝ, 0 < δ →
      Budget s δ (C*Real.logb 2 (2/δ)^(s-2)) (B δ) ((δ/2)^C) ∧
      (δ ≤ 1/4 → ∀ D L η : ℝ, 0 < η → Budget s δ D L η → c*Real.logb 2 (2/δ)^(s-2) ≤ D)

def Attainable (s : ℕ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ B η : ℝ, 1 ≤ B ∧ 0 < η ∧ Budget s δ (C*Real.logb 2 (2/δ)^e) B η

theorem optimal_dimension (upper : ExactUpper s) (lower : PeriodicLower s) :
    OptimalDimension s := by
  obtain ⟨C,B,hC,hB,H⟩ := upper
  obtain ⟨c,hc,h⟩ := lower
  refine ⟨c,C,B,hc,hC,hB,?_⟩
  intro δ hδ
  constructor
  · intro N _ f hf hu
    obtain ⟨d,hd,G,hs,hG,g,hg,_,F,L,hL,hb,hl,hw,_,he⟩ := H N δ hδ f hf hu
    exact ⟨d,hd,G,hs,hG,g,hg,F,L,hL,hb,hl,hw,he⟩
  intro hsmall D L η hη hb
  obtain ⟨f,hf,hfail⟩ := h δ hδ hsmall
  obtain ⟨P,hP⟩ := hfail L.toNNReal η hη
  obtain ⟨p,hge,hp⟩ := Nat.exists_infinite_primes P
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hu,hneed⟩ := hP p hp hge
  obtain ⟨d,hd,G,hs,hG,a,ha,F,K,hK,hb',hl,_,he⟩ := hb p (f p) (hf p) hu
  refine (hneed d G hs hG a ha F hb' ?_ he).trans hd
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
    (hK.trans (Real.le_coe_toNNReal _)) dist_nonneg)

theorem OptimalDimension.least (h : OptimalDimension s) :
    IsLeast {e : ℝ | Attainable s e} ((s-2 : ℕ):ℝ) := by
  obtain ⟨c,C,B,hc,hC,hB,H⟩ := h
  constructor
  · refine ⟨C,by exact_mod_cast hC,?_⟩
    intro δ hδ _
    refine ⟨B δ,(δ/2)^C,hB δ,by positivity,?_⟩
    rw [Real.rpow_natCast]
    exact (H δ hδ).1
  intro e he
  obtain ⟨A,_,ha⟩ := he
  by_contra! hlt
  have hg : 0 < ((s-2 : ℕ):ℝ) - e := sub_pos.mpr hlt
  obtain ⟨t,ht,hpow⟩ := ((eventually_ge_atTop (3:ℝ)).and
    ((tendsto_rpow_atTop hg).eventually (eventually_gt_atTop (A/c)))).exists
  have hpos : 0 < t := by linarith
  let δ := 2 / (2:ℝ)^t
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/4 := by
    have h8 : (8:ℝ) ≤ 2^t := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)
      norm_num
    unfold δ
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)]
    linarith
  have heq : Real.logb 2 (2/δ) = t := by
    unfold δ
    rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0),Real.logb_rpow (by norm_num) (by norm_num)]
  obtain ⟨L,η,_,hη,hbud⟩ := ha δ hδ (by linarith)
  have hbound := (H δ hδ).2 hd _ L η hη hbud
  rw [heq] at hbound
  change A/c < t^(((s-2 : ℕ):ℝ) - e) at hpow
  rw [Real.rpow_sub hpos,Real.rpow_natCast] at hpow
  exact (not_lt_of_ge hbound) (by
    have hbad := (div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hpos e)).mp hpow
    rwa [mul_comm c])

theorem least_exponent (upper : ExactUpper s) (lower : PeriodicLower s) :
    IsLeast {e : ℝ | Attainable s e} ((s-2 : ℕ):ℝ) :=
  (optimal_dimension upper lower).least

#print axioms optimal_dimension
#print axioms least_exponent
end Cyclic.Orders.Goal
end
