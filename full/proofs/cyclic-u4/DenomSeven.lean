import DenomCube

/-! Seven-position lemma, with the list length and density exponents
of Section 8.1. We use the tenth power of the objective throughout. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {H S : Type} [AddCommGroup H] [Fintype H]

theorem pr_finset {X : Type} [Fintype X] [Nonempty X] (F : Finset S)
    (P : S → X → Prop) :
    pr (fun x => ∃ v ∈ F, P v x) ≤ ∑ v ∈ F, pr (P v) := by
  have he : (fun x => ∃ v ∈ F, P v x) = (fun x => ∃ v : F, P v x) := by
    ext x
    exact ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩, fun ⟨v,h⟩ => ⟨v,v.property,h⟩⟩
  rw [he]
  exact (pr_union (fun v : F => P v)).trans_eq (sum_attach F (fun v => pr (P v)))

def freq (A : Finset H) (L : H → Finset S) (v : S) : ℝ :=
  rel A (fun x => v ∈ L x)

theorem freq_nonneg (A : Finset H) (L : H → Finset S) (v : S) : 0 ≤ freq A L v :=
  rel_nonneg _ _

theorem freq_sum {A : Finset H} (ha : 0 < dens A) (L : H → Finset S)
    {l : ℕ} (hs : ∀ x, (L x).card ≤ l) (F : Finset S) :
    ∑ v ∈ F, freq A L v ≤ l := by
  simp only [freq, rel, ← sum_div]
  rw [div_le_iff₀ ha]
  simp only [dens_len, ← sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (size_nonneg H)
  simp only [len, ← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ A, (l : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [@sum_boole S ℝ _ (fun v => v ∈ L x) (fun _ => Classical.propDecidable _) F]
      apply Nat.cast_le.mpr
      apply le_trans _ (hs x)
      apply card_le_card
      intro v hv
      simp only [mem_filter] at hv
      exact hv.2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem weighted_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 7 * b ^ 3 ≤ ((7/10:ℝ)*a + (3/10:ℝ)*b)^10 := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 7/10) (w₂ := 3/10) (by norm_num) (by norm_num) ha hb (by norm_num)
  have hh := pow_le_pow_left₀ (by positivity) h 10
  rw [mul_pow, ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hb,
    show (7/10:ℝ) * ↑(10:ℕ) = ↑(7:ℕ) by norm_num,
    show (3/10:ℝ) * ↑(10:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at hh
  exact hh

theorem small_cost {a b q m t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (h : a ≤ t^5) (hm : m^10 ≤ q^10 * (a^9*b^3)) :
    m ≤ q*t*((7/10:ℝ)*a + (3/10:ℝ)*b) := by
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  refine hm.trans ?_
  calc
    _ = q^10 * (a^2 * (a^7*b^3)) := by ring
    _ ≤ q^10 * ((t^5)^2 * ((7/10:ℝ)*a + (3/10:ℝ)*b)^10) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ ha h 2) (weighted_bound ha hb)
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem rare_mass {E : Box H → Prop} {A : Idx → Finset H}
    (hq : 0 < pr (rect E A)) (hm : ∀ A', score E A' ≤ score E A)
    (L : Idx → H → Finset S) {l : ℕ} (hs : ∀ i x, (L i x).card ≤ l)
    {t : ℝ} (ht : 0 ≤ t) (F : Finset S)
    (hF : ∀ v ∈ F, freq (A base) (L base) v ≤ t^5) (i : Idx) (hi : i ≠ base) :
    pr (fun u => ∃ v ∈ F, rect E A u ∧ v ∈ L base u.1 ∧ v ∈ L i (vertex i u))
      ≤ pr (rect E A) * t * l := by
  let a := freq (A base) (L base)
  let b := freq (A i) (L i)
  apply (pr_finset F (fun v u => rect E A u ∧ v ∈ L base u.1 ∧
    v ∈ L i (vertex i u))).trans
  calc
    _ ≤ ∑ v ∈ F, pr (rect E A)*t*((7/10:ℝ)*a v + (3/10:ℝ)*b v) := by
      apply sum_le_sum
      intro v hv
      exact small_cost (freq_nonneg _ _ _) (freq_nonneg _ _ _) hq.le ht (hF v hv)
        (trim_mass hq hm hi (fun x => v ∈ L base x) (fun x => v ∈ L i x))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha : ∑ v ∈ F, a v ≤ l := freq_sum (dens_pos hq base) _ (hs base) F
      have hb : ∑ v ∈ F, b v ≤ l := freq_sum (dens_pos hq i) _ (hs i) F
      linarith only [ha,hb]

#print axioms rare_mass

theorem heavy_card {A : Finset H} (ha : 0 < dens A) (L : H → Finset S)
    {l : ℕ} (hl : 1 ≤ l) (hs : ∀ x, (L x).card ≤ l) (T : Finset S)
    (hT : ∀ v ∈ T, (1/(14*(l:ℝ)))^5 ≤ freq A L v) :
    T.card ≤ l * (14*l)^5 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h := (sum_le_sum hT).trans (freq_sum ha L hs T)
  rw [sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

/-- A symbol list at the base covered by the other seven positions on a
positive-density event is captured by one fixed short list on many cubes. -/
theorem seven_position (E : Box H → Prop) (L : Idx → H → Finset S)
    (l : ℕ) (hl : 1 ≤ l) (hs : ∀ i x, (L i x).card ≤ l) (hE : 0 < pr E)
    (h : ∀ u, E u → ∀ v ∈ L base u.1, ∃ i : Idx, i ≠ base ∧ v ∈ L i (vertex i u)) :
    ∃ T : Finset S, T.card ≤ l*(14*l)^5 ∧
      pr E^10/2 ≤ pr (fun u => E u ∧ L base u.1 ⊆ T) := by
  obtain ⟨A,hA,hm⟩ := maximize E
  have hq := (pow_pos hE 10).trans_le hA
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  let t : ℝ := 1 / (14*l)
  let a := freq (A base) (L base)
  let U := univ.biUnion (L base)
  let T := U.filter (fun v => t^5 ≤ a v)
  let F := U.filter (fun v => ¬t^5 ≤ a v)
  have hF : ∀ v ∈ F, a v ≤ t^5 := fun _ hv => (not_le.mp (mem_filter.mp hv).2).le
  refine ⟨T, heavy_card (dens_pos hq base) _ hl (hs base) T
    (fun _ hv => (mem_filter.mp hv).2), ?_⟩
  let bad := fun (i : {i : Idx // i ≠ base}) (u : Box H) =>
    ∃ v ∈ F, rect E A u ∧ v ∈ L base u.1 ∧ v ∈ L i (vertex i u)
  have hbad : ∀ i, pr (bad i) ≤ pr (rect E A)*t*l := fun i =>
    rare_mass hq hm L hs (by unfold t; positivity) F hF i i.property
  have hb := pr_union_bound hbad
  rw [count_nonbase] at hb
  have he : 7 * (pr (rect E A)*t*l) = pr (rect E A)/2 := by
    unfold t
    field_simp
    ring
  rw [he] at hb
  have hr : pr (fun u => rect E A u ∧ ¬ L base u.1 ⊆ T) ≤ pr (rect E A)/2 := by
    apply le_trans _ hb
    apply pr_mono
    rintro u ⟨hu,hfail⟩
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hfail
    obtain ⟨i,hi,hh⟩ := h u hu.1 v hv
    have hvu : v ∈ U := mem_biUnion.mpr ⟨u.1,mem_univ _,hv⟩
    have hvf : v ∈ F := mem_filter.mpr ⟨hvu,fun e => hv' (mem_filter.mpr ⟨hvu,e⟩)⟩
    exact ⟨⟨i,hi⟩,v,hvf,hu,hv,hh⟩
  have hc := pr_subtract (P := rect E A) (Q := fun u => L base u.1 ⊆ T) le_rfl hr
  exact (show pr E^10/2 ≤ pr (rect E A)-pr (rect E A)/2 by linarith only [hA]).trans
    (hc.trans (pr_mono fun _ hh => ⟨hh.1.1, hh.2⟩))

#print axioms seven_position

theorem retained {E F : Box H → Prop} {K : ℝ}
    (hk : 2 ≤ K) (he : size H^4/K ≤ num E) (hf : pr E^10/2 ≤ pr F) :
    size H^4/K^11 ≤ num F := by
  have hp : 0 < K := by linarith
  have ha : 1/K ≤ pr E := by
    rw [le_pr, box_size, div_mul_eq_mul_div, one_mul]
    exact he
  suffices hb : 1/K^11 ≤ pr F by
    rw [le_pr, box_size, div_mul_eq_mul_div, one_mul] at hb
    exact hb
  apply le_trans _ hf
  calc
    _ = (1/K)^10/K := by rw [div_pow, one_pow, div_div, pow_succ K 10]
    _ ≤ (1/K)^10/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hk
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 10) (by norm_num)

theorem pr_pos {E : Box H → Prop} {K : ℝ} (hk : 2 ≤ K)
    (he : size H^4/K ≤ num E) : 0 < pr E := by
  have hp : 0 < K := by linarith
  rw [pr_num]
  exact div_pos ((div_pos (pow_pos (size_pos H) 4) hp).trans_le he) (size_pos _)

theorem seven_position_num (E : Box H → Prop) (L : Idx → H → Finset S)
    (l : ℕ) (hl : 1 ≤ l) (hs : ∀ i x, (L i x).card ≤ l)
    {K : ℝ} (hk : 2 ≤ K) (hE : size H^4/K ≤ num E)
    (h : ∀ u, E u → ∀ v ∈ L base u.1, ∃ i : Idx, i ≠ base ∧ v ∈ L i (vertex i u)) :
    ∃ T : Finset S, T.card ≤ l*(14*l)^5 ∧
      size H^4/K^11 ≤ num (fun u => E u ∧ L base u.1 ⊆ T) := by
  obtain ⟨T,hT,hp⟩ := seven_position E L l hl hs (pr_pos hk hE) h
  exact ⟨T,hT,retained hk hE hp⟩

#print axioms seven_position_num
end Cyclic.Denom
end
