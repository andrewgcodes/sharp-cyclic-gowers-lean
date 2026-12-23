import DenomExactIndividual

/-! Apply the common-denominator theorem to the two lists.
The new event only uses agreement and the global palette. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


def Result (A : H → Prop) (f : H → V) (K : ℝ) (loss rank bits : ℕ) : Prop :=
  ∃ d ≤ rank, ∃ (W : Fin d → V) (S : Finset H), size H/K^loss ≤ len S ∧
    ∀ x ∈ S, A x ∧ IBox bits W (f x)

omit [AddCommGroup H] in
theorem Result.mono {A : H → Prop} {f : H → V} {a' b' c' : ℕ}
    (h : Result A f K a b c) (hk : 2 ≤ K)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : Result A f K a' b' c' := by
  obtain ⟨d,hd,W,S,hs,hw⟩ := h
  have hp : 0 < K := by linarith
  exact ⟨d,hd.trans hb,W,S,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by linarith) ha)).trans hs,fun x hx =>
      ⟨(hw x hx).1,(hw x hx).2.mono hc⟩⟩

omit [AddCommGroup H] in
theorem Result.restrict {A S : H → Prop} {f g : H → V} (h : Result S f K a b c)
    (hS : ∀ x, S x → A x ∧ f x = g x) : Result A g K a b c := by
  obtain ⟨d,hd,W,T,ht,hw⟩ := h
  refine ⟨d,hd,W,T,ht,?_⟩
  intro x hx
  obtain ⟨hs,h'⟩ := hw x hx
  obtain ⟨ha,he⟩ := hS x hs
  exact ⟨ha,he ▸ h'⟩

theorem combine [Module ℚ V] {A : H → Prop} {f : H → V} {E : Box H → Prop}
    {P : Fin d → V} {U : Fin e → V}
    (hk : 2 ≤ K) (hE : 1/K^a ≤ pr E)
    (hr : ∀ x, A x → RBox b P (f x))
    (hi : ∀ u, E u → internal A u ∧ IBox c U (delta f u))
    (hn : 2 ≤ n) (hd : d+e ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    Result A f K ((a+1)*11) n (n^33) := by
  let Z := Fintype.linearCombination ℚ (Fin.append P U)
  have hkn : 2 ≤ K^(a+1) := hk.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (show 1 ≤ a+1 by omega))
  have he : size H^4/K^(a+1) ≤ num E := by
    rw [← box_size, ← popular]
    have hp : 0 < K := by linarith
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))).trans hE
  have hbox (u) (hu : E u) (i : Idx) : RationalBox n Z (f (vertex i u)) :=
    rBox_as_map (((hr _ ((hi u hu).1 i)).mono hb).left U)
  have halt (u) (hu : E u) : IntegralBox n Z (delta f u) :=
    iBox_as_map (IBox.right P ((hi u hu).2.mono hc))
  obtain ⟨W,S,hs,hW⟩ := common_label_box_columns E (fun _ => f) Z n hn hd hbox hkn he halt
  rw [← pow_mul] at hs
  refine ⟨d+e,hd,W,S,hs,?_⟩
  intro x hx
  obtain ⟨⟨t,ht⟩,hz⟩ := hW x hx
  have ha := (hi (x,t) ht).1 base
  rw [vertex_base] at ha
  exact ⟨ha,hz⟩

def budget (a b n : ℕ) :=
  2 + (rationalRank a b n + (1+paletteRank (indRank a n))) +
    rationalBits a b n + indBits a n

def finalLoss (a b : ℕ) := (eventLoss a b+1)*11

theorem stages [Module ℚ V] {A : H → Prop} {g f : H → V}
    {B : H → H → V} {P : Finset (H → V)} {D : Finset V} {T : H → Finset V}
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hf : len (values f) ≤ 2^n)
    (ha : size H/K^a ≤ num (fun x => A x ∧ g x = f x))
    (hp : len P ≤ K^a) (hd : len D ≤ K^a) (ht : ∀ h, len (T h) ≤ K^a)
    (herr : errors P ⊆ D) (hw : ∀ p ∈ P, spoken (values f) a p)
    (hg : parts g P D) (hrow : ∀ h, rowEquation (Cube.deriv g h) (B h) P (T h))
    (hcover : RowCover B K n b) :
    Result A f K (finalLoss a b) (budget a b n) ((budget a b n)^33) := by
  obtain ⟨S,r,W,hS,hs,hr,hw'⟩ :=
    rational_stage hn hk hkn hf ha (fun _ hx => hx.2) hp ht hrow hcover
  obtain ⟨E,U,he,hu⟩ := integral_stage hn hk hkn hf hs hp hd herr hw hg
  have hi (u) (h : E u) : internal S u ∧ IBox (indBits a n) U (delta f u) := by
    obtain ⟨h₁,h₂⟩ := hu u h
    have eq : (fun i => g (vertex i u)) = (fun i => f (vertex i u)) :=
      funext (fun i => (hS _ (h₁ i)).2)
    rw [delta,eq] at h₂
    exact ⟨h₁,h₂⟩
  have hb : 2 ≤ budget a b n := by unfold budget; omega
  have hd' : r + (1+paletteRank (indRank a n)) ≤ budget a b n := by unfold budget; omega
  have hc : rationalBits a b n ≤ budget a b n := by unfold budget; omega
  have hd'' : indBits a n ≤ budget a b n := by unfold budget; omega
  exact (combine hk he hw' hi hb hd' hc hd'').restrict (fun x hx => ⟨(hS x hx).1,rfl⟩)

#print axioms combine
#print axioms stages
end Cyclic.Denom.Exact
end
