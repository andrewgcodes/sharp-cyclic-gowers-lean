import NetworkRankReal

/-! The rank refinement of Section 7.2. All coefficient estimates are rational.
The projection is used before applying the rank inequality, so dependencies
among arbitrary output columns cost no height. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

namespace RankBound
open Short (SmallVec)
variable [Module ℚ V]
variable {m r : ℕ}

variable {U : H → Fin d → V} {A : Finset V} {R : Rel H d}

def Covers (m : ℕ) (U : H → Fin d → V) (R : Rel H d) (P : Fin k → V) :=
  ∀ x y a b c, R x y a b c → Box m P (ev (U x) a) ∧
    Box m P (ev (U y) b) ∧ Box m P (ev (U (x+y)) c)

omit [Fintype H] [Module ℚ V] in
lemma Covers.at_occ {P : Fin k → V} (h : Covers m U R P) :
    ∀ x, ∀ c ∈ occ R x, Box m P (ev (U x) c) := by
  rintro x c ⟨y,a,b,he|he|he⟩
  · have hh := (h _ _ _ _ _ he).2.2
    rw [add_sub_cancel] at hh
    exact hh
  · exact (h _ _ _ _ _ he).1
  · exact (h _ _ _ _ _ he).2.1

omit [Fintype H] [Module ℚ V] in
lemma valid_more (h : Valid (2^n) U A R) (g : n ≤ m) : Valid (2^m) U A R := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) g
  intro x y a b c hr
  obtain ⟨ha,hb,hc,hh⟩ := h _ _ _ _ _ hr
  exact ⟨fun i => (ha i).trans he,fun i => (hb i).trans he,fun i => (hc i).trans he,hh⟩

lemma lift_ge (n : ℕ) : n ≤ liftBits n :=
  ((Nat.le_self_pow (by decide : 25 ≠ 0) n).trans (Nat.le_self_pow (by decide : 9 ≠ 0) _)).trans
    (Nat.le_self_pow (by decide : 7 ≠ 0) _)

theorem reduce_rank (hrad : Gowers.Rank.Radial) (hn : 2 ≤ n) (hd : d ≤ n) (hk : k ≤ n)
    (h : Valid (2^n) U A R) (P : Fin k → V) (hc : Covers (2^n) U R P) :
    ∃ (r : ℕ) (W : Fin r → V) (J : H×H → Prop), r ≤ 100000*(1+d)^2 ∧
      num J ≤ size H^2/100 ∧ Covers (2^((liftBits n)^6)) U (trim R J) W := by
  obtain ⟨Z,D,hZ,he⟩ := project_lists hn hd hk h P hc.at_occ
  let L := fun x => LinearMap.range (realMap (Z x))
  obtain ⟨T,ht,hg⟩ := Gowers.Rank.triple hrad L d (fun _ => realMap_range _)
  let J := fun z : H × H => ¬ Gowers.Rank.Direct (L z.1) (L z.2) (L (z.1+z.2)) T
  obtain ⟨r,hr,W,hw⟩ := compress (hn.trans (lift_ge n)) (hk.trans (lift_ge n)) T D
  have hc' (x) (c : Vec d) (hc : c ∈ occ R x) (ht : embed k (Z x (rat c)) ∈ T) :
      Box (2^((liftBits n)^6)) W (ev (U x) c) := by
    obtain ⟨hs,he'⟩ := hZ x c hc
    exact he' ▸ hw _ hs ht
  refine ⟨r,W,J,hr.trans ht,?_,?_⟩
  · have hf : (99:ℝ)/100 * size H^2 ≤ num (fun z : H×H =>
        Gowers.Rank.Direct (L z.1) (L z.2) (L (z.1+z.2)) T) := hg
    unfold J
    rw [Cube.num_complement,size_prod]
    linarith
  · rintro x y a b c ⟨hj,hrel⟩
    have hdir : Gowers.Rank.Direct (L x) (L y) (L (x+y)) T := not_not.mp hj
    have hs : embed k (Z x (rat a)) + embed k (Z y (rat b)) +
        embed k (Z (x+y) (rat c)) ∈ T := by
      rw [← map_add,← map_add,he _ _ _ _ _ hrel,map_zero]
      exact T.zero_mem
    obtain ⟨ha,hb,hc⟩ := hdir _ (embed_mem _ _) _ (embed_mem _ _) _ (embed_mem _ _) hs
    obtain ⟨ha',hb',hc'₀⟩ := three_occ (R := R) hrel
    exact ⟨hc' _ _ ha' ha,hc' _ _ hb' hb,hc' _ _ hc'₀ hc⟩

omit [Module ℚ V] in
theorem preliminary (hn : 2 ≤ n) (hd : d ≤ n)
    (U : H → Fin d → V) (A : Finset V) (ha : A.card ≤ 2^n)
    (R : Rel H d) (h : Valid (2^n) U A R) :
    ∃ (k : ℕ) (P : Fin k → V) (E : H×H → Prop), k ≤ n^42 ∧
      num E ≤ 4*size H^2/100 ∧ Covers (2^(n^42)) U (trim R E) P := by
  obtain ⟨E,hE,hr⟩ := prune R hn hd
  obtain ⟨k,P,F,hk,_,hF,hc⟩ := cover hn hd ha hr (h.trim E)
  refine ⟨k,P,fun z => E z ∨ incident F z,hk,?_,?_⟩
  · apply (num_union _ _).trans
    linarith [incident_bound F,mul_le_mul_of_nonneg_right hF (size_nonneg H)]
  · rintro x y a b c ⟨he,r⟩
    have hr' : trim R E x y a b c := ⟨fun h => he (Or.inl h),r⟩
    obtain ⟨ha,hb,hc'⟩ := three_occ hr'
    have hi : ¬ (F x ∨ F y ∨ F (x+y)) := fun h => he (Or.inr h)
    exact ⟨hc x (fun e => hi (Or.inl e)) a ha,
      hc y (fun e => hi (Or.inr (Or.inl e))) b hb,
      hc (x+y) (fun e => hi (Or.inr (Or.inr e))) c hc'⟩

def rankBits (n : ℕ) := (liftBits (n^42))^6

theorem network_rank (hrad : Gowers.Rank.Radial) (hn : 2 ≤ n) (hd : d ≤ n)
    (U : H → Fin d → V) (A : Finset V) (ha : A.card ≤ 2^n)
    (R : Rel H d) (h : Valid (2^n) U A R) :
    ∃ (r : ℕ) (W : Fin r → V) (E : H×H → Prop), r ≤ 100000*(1+d)^2 ∧
      num E ≤ size H^2/20 ∧ Covers (2^rankBits n) U (trim R E) W := by
  obtain ⟨k,P,E,hk,hE,hc⟩ := preliminary hn hd U A ha R h
  have hu : n ≤ n^42 := Nat.le_self_pow (by decide) _
  obtain ⟨r,W,J,hr,hJ,hw⟩ := reduce_rank hrad (hn.trans hu) (hd.trans hu) hk
    (valid_more (h.trim E) hu) P hc
  refine ⟨r,W,fun z => E z ∨ J z,hr,?_,?_⟩
  · apply (num_union _ _).trans
    linarith [sq_nonneg (size H)]
  · rintro x y a b c ⟨h₁,h₂⟩
    exact hw x y a b c ⟨fun hj => h₁ (Or.inr hj),fun he => h₁ (Or.inl he),h₂⟩

#print axioms reduce_rank
#print axioms network_rank

end RankBound
end Cyclic.Network
end
