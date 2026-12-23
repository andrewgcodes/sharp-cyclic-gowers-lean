import OrdersApexGrowth
import OrdersApexCombined

/-! Allow arbitrary integer curves on the segment [0,N) with
independent step, arithmetic height, and Lipschitz budgets, all
chosen after the threshold and before the period. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil
open scoped BigOperators NNReal ComplexConjugate
set_option autoImplicit false

abbrev Height := ∀ {d : ℕ}, Model d → ℕ → Prop

def CurveBudget (H : Height) (s : ℕ) (δ D : ℝ) (k M : ℕ) (L : ℝ≥0) (η : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
    ∃ d : ℕ, (d:ℝ) ≤ D ∧ ∃ G : Model d, G.step ≤ k ∧ H G M ∧
      ∃ g : ℤ → Vec d, G.Curve g ∧ ∃ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) ∧
        (LipschitzWith L F ∨ G.WordLipschitz L F) ∧
        η ≤ ‖𝔼 x, f x * conj (F (G.project (g x.val)))‖

def CurveAttainable (H : Height) (s : ℕ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η ∧ CurveBudget H s δ (C*Real.logb 2 (2/δ)^e) k M L η

def CurveLower (H : Height) (s : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∀ (k M : ℕ) (L : ℝ≥0) (η D : ℝ), 0 < η →
    CurveBudget H s δ D k M L η → Lower.scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ D

variable {H : Height} {s k M : ℕ} {δ D B η : ℝ} {L : ℝ≥0}

theorem Budget.curves (h : Budget s δ D B η) (hh : ∀ {d} (G : Model d), G.Realized → H G 1) :
    CurveBudget H s δ D (s-1) 1 B.toNNReal η := by
  intro N _ f hf hu
  obtain ⟨d,hd,G,hk,hG,a,ha,F,K,hK,hb,hl,_,he⟩ := h N f hf hu
  obtain ⟨v,rfl⟩ := G.ofVec.surjective a
  obtain ⟨g,hg,heq⟩ := ((G.linear_iff _).mpr ha).polynomial.lift_zmod
  refine ⟨d,hd,G,hk.le,hh G hG,g,hg,F,hb,Or.inl ?_,he.trans_eq ?_⟩
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (hK.trans (Real.le_coe_toNNReal _)) dist_nonneg)
  congr 1
  apply Finset.expect_congr rfl
  intro x _
  have hg' : G.EquivMod (g x.val) (G.orbit v x) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using heq x.val
  rw [G.project_eq.mpr hg',← G.ofVec_pow]
  rfl

theorem curve_lower_two (H : Height) : CurveLower H 2 := by
  intro δ _ hu k M L η D hη hb
  obtain ⟨d,hd,G,_,_,g,_,F,_,_,hc⟩ := hb 2 (Gowers.chi 1)
    (fun x => (Gowers.norm_chi _ x).le)
    ((by linarith : δ ≤ 1).trans_eq (Gowers.U_chi le_rfl (1 : ZMod 2)).symm)
  have hpos : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have hg (x : ℤ) : g x = 0 := Subsingleton.elim _ _
    simp only [hg,← Finset.expect_mul,Gowers.chi_expect,if_neg one_ne_zero,zero_mul,norm_zero] at hc
    exact hη.not_ge hc
  exact le_trans (by simpa [Lower.scale] using (show (1:ℝ) ≤ d by exact_mod_cast hpos)) hd

theorem curve_lower_of_family (hs : 2 ≤ s)
    (h : 3 ≤ s → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
      ∃ f : Lower.Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
        (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
        ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
          ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
            ∀ d, ∀ G : Model d, G.step ≤ k → H G M →
            ∀ g : ℤ → Vec d, G.Curve g →
            ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
            η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
              Lower.scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ)) : CurveLower H s := by
  rcases hs.eq_or_lt with h2|h3
  · subst s
    exact curve_lower_two H
  intro δ hδ hu k M L η D hη hb
  obtain ⟨f,hf,hn,hfail⟩ := h h3 hδ hu
  obtain ⟨P,hP⟩ := hfail k M L η hη
  obtain ⟨p,hge,hp⟩ := Nat.exists_infinite_primes P
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d,hd,G,hk,hG,g,hg,F,hb',hl,he⟩ := hb p (f p) (fun x => (hf p x).le) (hn p)
  exact (hP p hp hge d G hk hG g hg F hb' hl he).trans hd

theorem CurveLower.least (h : CurveLower H s) (hs : 2 ≤ s)
    (hh : ∀ {d} (G : Model d), G.Realized → H G 1) (upper : ExactUpper s) :
    IsLeast {e : ℝ | CurveAttainable H s e} ((s-2 : ℕ):ℝ) := by
  constructor
  · obtain ⟨C,hC,hatt⟩ := (optimal_of_upper hs upper).least.1
    refine ⟨C,hC,?_⟩
    intro δ hδ hu
    obtain ⟨B,η,_,hη,hbud⟩ := hatt δ hδ hu
    exact ⟨s-1,1,B.toNNReal,η,hη,hbud.curves hh⟩
  intro e he
  obtain ⟨A,_,ha⟩ := he
  refine exponent_of_growth (A := A) (Lower.scale_pos (s-2)) ?_
  intro δ hδ hd
  obtain ⟨k,M,L,η,hη,hbud⟩ := ha δ hδ (by linarith)
  exact h δ hδ hd k M L η _ hη hbud

#print axioms Budget.curves
#print axioms curve_lower_two
#print axioms curve_lower_of_family
#print axioms CurveLower.least
end Cyclic.Orders.Goal
end
