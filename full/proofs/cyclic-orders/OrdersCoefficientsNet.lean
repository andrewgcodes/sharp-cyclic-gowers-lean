import OrdersCoefficientsNetStep

/-! Metric three-list theorem. The polynomial cost radius uses the same
power budget as the output length and bit limit, including when t=0. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Net
open Finset Network Counting
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H] [Fintype H]
variable {n t d k M N D : ℕ} {P : Fin k → V} {S : Submodule ℚ V} {x : V}
variable {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {B : Balls V}

theorem propagate (h : Valid B t (2^n) U A R) (hB : Short.Lift.Stable B)
    (hn : 2 ≤ n) (hd : d ≤ n) (hr : Robust n R)
    (a : Fin (n+10) → H) (J : Finset (Fin (n+10))) (L : Finset H) (hb : L.card ≤ width n) :
    ∃ K : Finset H, K.card ≤ budget n J.card ∧
      ∀ {k : ℕ} (P : Fin k → V), Keeps n U P K →
        ∀ s ∈ sums a J, Net.Layer B (J.card * (width n * (n*t))) U P R s L (cost n J.card) := by
  induction J using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L,by simpa [budget] using hb,?_⟩
    intro k P hp s hs
    have hs' : s = 0 := by simpa [sums,CyclicSampling.sample] using hs
    subst s
    rw [card_empty,zero_mul]
    exact zero h hp
  | @insert i J hi ih =>
    obtain ⟨C,hc,ht⟩ := choose_parents hn hd hr a J i hi hb
    obtain ⟨K,hk,hi'⟩ := ih C hc
    refine ⟨K ∪ (edges 0 L C ∪ edges (a i) L C),?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact budget_succ hk hb hc
    intro k P hp s hs
    obtain ⟨u,hu,r,hr',rfl⟩ := sums_decomp a i J hs
    have hp' : Keeps n U P (edges r L C) := by
      apply hp.mono
      intro y hy
      apply mem_union_right
      rcases mem_insert.mp hr' with rfl | hr'
      · exact mem_union_left _ hy
      · rw [mem_singleton.mp hr'] at hy
        exact mem_union_right _ hy
    have hparent := hi' P (hp.mono subset_union_left) u hu
    rw [card_insert_of_notMem hi,add_mul,one_mul,
      show cost n (J.card+1) = growth n * cost n J.card by
        unfold cost; rw [pow_succ',mul_assoc]]
    exact Net.step h hB hn hd rfl hb hp' (ht u hu r hr') hparent

lemma radius_le (hn : 2 ≤ n) : (n+10)*(width n*(n*t)) ≤ n^42*t := by
  have h1 := Nat.mul_le_mul (levels_bound hn) (Nat.mul_le_mul_right n (width_le hn))
  rw [← pow_succ,← pow_add] at h1
  rw [← mul_assoc (width n),← mul_assoc]
  exact Nat.mul_le_mul_right _ (h1.trans (Nat.pow_le_pow_right (by omega) (by decide)))

lemma Rep.box (hB : Short.Lift.Stable B) (h : Rep S M P (D • x)) (hS : Charged B N S)
    (hp : 0 < D) (hd : D ≤ M) (hm : M ≤ 2^n) :
    Thick B N (Denom.Exact.RBox n P) x := by
  obtain ⟨y,⟨z,hz,rfl⟩,hy⟩ := h
  have hD : (D:ℚ) ≠ 0 := by positivity
  refine ⟨(D:ℚ)⁻¹ • ev P z,⟨D,z,hp,hd.trans hm,fun i => (hz i).trans hm,?_⟩,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ hD]
    rfl
  · have h' := hB (D:ℚ)⁻¹ (hS _ hy)
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hD] at h'
    exact h'

theorem cover (hn : 2 ≤ n) (hd : d ≤ n) (ha : A.card ≤ 2^n)
    (hr : Robust n R) (h : Valid B t (2^n) U A R) (hB : Short.Lift.Stable B) :
    ∃ (k : ℕ) (P : Fin k → V) (F : H → Prop), k ≤ n^42 ∧
      (∀ i, ∃ x j, P i = U x j) ∧ num F ≤ size H / 100 ∧
      ∀ z, ¬ F z → ∀ c ∈ occ R z, Thick B (n^42*t) (Denom.Exact.RBox (n^42) P) (ev (U z) c) := by
  let L := fun v z => ∃ c ∈ occ R z, ev (U z) c = v
  obtain ⟨a,F,hF,ha'⟩ := hit A ha L
  have h₀ : ({0} : Finset H).card ≤ width n := by
    rw [card_singleton]
    exact width_pos hn
  obtain ⟨K,hK,hL⟩ := Net.propagate h hB hn hd hr a univ {0} h₀
  rw [card_univ,Fintype.card_fin] at hK hL
  obtain ⟨k,P,hk,hP,hkeep⟩ := concat U K n
  refine ⟨k,P,F,?_,hP,hF,?_⟩
  · rw [hk]
    exact (Nat.mul_le_mul_right _ hK).trans (length_bound hn hd)
  intro z hz c hc
  obtain ⟨s,hs,b,hb,he⟩ := ha' z hz _ (occurs h hc).2 ⟨c,hc,rfl⟩
  obtain ⟨S,l,hS,hl,hl',hw⟩ := hL P hkeep s hs
  have hw' := hw 0 (mem_singleton_self _)
  rw [add_zero] at hw'
  rw [← he]
  exact ((hw' b hb).box hB hS hl hl' (cost_bound hn)).mono (radius_le hn) (fun _ => id)

theorem network (hn : 2 ≤ n) (hd : d ≤ n) (ha : A.card ≤ 2^n)
    (h : Valid B t (2^n) U A R) (hB : Short.Lift.Stable B) :
    ∃ (k : ℕ) (P : Fin k → V) (E : H × H → Prop), k ≤ n^42 ∧
      (∀ i, ∃ x j, P i = U x j) ∧ num E ≤ size H ^ 2 / 20 ∧
      ∀ x y, ¬ E (x,y) → ∀ u v w, R x y u v w →
        Thick B (n^42*t) (Denom.Exact.RBox (n^42) P) (ev (U x) u) ∧
        Thick B (n^42*t) (Denom.Exact.RBox (n^42) P) (ev (U y) v) ∧
        Thick B (n^42*t) (Denom.Exact.RBox (n^42) P) (ev (U (x+y)) w) := by
  obtain ⟨E,hE,hr⟩ := Network.prune R hn hd
  have htrim : Valid B t (2^n) U A (trim R E) := fun x y u v w h' => h x y u v w h'.2
  obtain ⟨k,P,F,hk,hP,hF,hc⟩ := Net.cover hn hd ha hr htrim hB
  refine ⟨k,P,fun p => E p ∨ incident F p,hk,hP,?_,?_⟩
  · apply (num_union _ _).trans
    have hi := incident_bound F
    have hf := mul_le_mul_of_nonneg_right hF (size_nonneg H)
    linarith [sq_nonneg (size H)]
  intro x y hxy u v w r
  have hr' : trim R E x y u v w := ⟨fun he => hxy (Or.inl he),r⟩
  obtain ⟨hu,hv,hw⟩ := three_occ hr'
  have hi : ¬ (F x ∨ F y ∨ F (x+y)) := fun he => hxy (Or.inr he)
  exact ⟨hc x (fun e => hi (Or.inl e)) u hu,
    hc y (fun e => hi (Or.inr (Or.inl e))) v hv,
    hc (x+y) (fun e => hi (Or.inr (Or.inr e))) w hw⟩

#print axioms propagate
#print axioms network
end Cyclic.Orders.Coefficients.Net
end
