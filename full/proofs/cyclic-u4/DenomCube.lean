import CubeHierarchy

/-! The rectangular bound for the three-cube and the finite maximization
used in the seven-position lemma. All probabilities are ambient. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H]

omit [Fintype H] in
theorem vertex_base (u : Box H) : vertex base u = u.1 := by
  simp [vertex, base, shift, addAt]

def rect (E : Box H → Prop) (A : Idx → Finset H) (u : Box H) : Prop :=
  E u ∧ ∀ i, vertex i u ∈ A i

def dens (S : Finset H) : ℝ := pr (fun x => x ∈ S)

theorem dens_len (S : Finset H) : dens S = len S / size H := by
  simp [dens, pr_num, num, len]

theorem dens_nonneg (S : Finset H) : 0 ≤ dens S := (pr_range _).1

def volume (A : Idx → Finset H) : ℝ :=
  dens (A base) ^ 3 * ∏ i ∈ univ.erase base, dens (A i)

theorem rect_three (E : Box H → Prop) (A : Idx → Finset H) (i j k : Idx)
    (hinj : Function.Injective (fun u : Box H => (u.1, vertex i u, vertex j u, vertex k u))) :
    pr (rect E A) ≤ dens (A base) * (dens (A i) * (dens (A j) * dens (A k))) := by
  let R := fun y : Box H => y.1 ∈ A base ∧ y.2.1 ∈ A i ∧ y.2.2.1 ∈ A j ∧ y.2.2.2 ∈ A k
  have h : num (rect E A) ≤ num R := by
    apply num_inj (fun u => (u.1, vertex i u, vertex j u, vertex k u))
    · intro u hu
      exact ⟨vertex_base u ▸ hu.2 base, hu.2 i, hu.2 j, hu.2 k⟩
    · exact fun _ _ _ _ h => hinj h
  rw [pr_num]
  apply (div_le_div_of_nonneg_right h (size_nonneg _)).trans_eq
  unfold R
  rw [num_prod (fun x => x ∈ A base)
        (fun y : Trip H => y.1 ∈ A i ∧ y.2.1 ∈ A j ∧ y.2.2 ∈ A k),
      num_prod (fun x => x ∈ A i) (fun y : H × H => y.1 ∈ A j ∧ y.2 ∈ A k),
      num_prod (fun x => x ∈ A j) (fun y => y ∈ A k)]
  simp only [dens, pr_num, div_mul_div_comm, Box, size_prod]

theorem rect_one (E : Box H → Prop) (A : Idx → Finset H) (i : Idx) (hi : i ≠ base) :
    pr (rect E A) ≤ dens (A base) * dens (A i) := by
  have h : pr (rect E A) ≤ pr (fun u : Box H => u.1 ∈ A base ∧ vertex i u ∈ A i) :=
    pr_mono (fun u hu => ⟨vertex_base u ▸ hu.2 base, hu.2 i⟩)
  apply h.trans_eq
  rw [pr_pair (fun x (t : Trip H) => x ∈ A base ∧ vertex i (x,t) ∈ A i)]
  conv_rhs => lhs; unfold dens pr Law.probability
  rw [← Law.avg_mul]
  apply Law.avg_congr
  intro x _
  by_cases hx : x ∈ A base
  · simp only [hx, true_and, if_true, one_mul]
    exact uniform_vertex (fun z => z ∈ A i) x i hi
  · simp [hx, pr_num, num]

/-- The axes and the triple 110,101,111 are both unimodular.
The one remaining position 011 is uniform given the base. -/
theorem cube_bound (E : Box H → Prop) (A : Idx → Finset H) :
    pr (rect E A) ^ 3 ≤ volume A := by
  have ha := rect_three E A (true,false,false) (false,true,false) (false,false,true) (by
    rintro ⟨x,a,b,c⟩ ⟨y,d,e,f⟩
    simp [vertex, shift, addAt]
    rintro rfl h₁ h₂ h₃
    exact ⟨rfl, add_left_cancel h₁, add_left_cancel h₂, add_left_cancel h₃⟩)
  have hb := rect_three E A (true,true,false) (true,false,true) (true,true,true) (by
    rintro ⟨x,a,b,c⟩ ⟨y,d,e,f⟩
    simp [vertex, shift, addAt]
    rintro rfl h₁ h₂ h₃
    have h₄ := add_left_cancel h₁
    have h₅ := add_left_cancel h₂
    have h₆ := add_left_cancel h₃
    rw [h₄] at h₆
    have h₇ := add_left_cancel h₆
    rw [h₇] at h₅
    have h₈ := add_right_cancel h₅
    rw [h₈] at h₄
    exact ⟨rfl, h₈, add_left_cancel h₄, h₇⟩)
  have hc := rect_one E A (false,true,true) (by decide)
  have hq := (pr_range (rect E A)).1
  have h := mul_le_mul (mul_le_mul ha hb hq (hq.trans ha)) hc hq
    (mul_nonneg (hq.trans ha) (hq.trans hb))
  have hu : univ.erase base =
      {(true,false,false),(false,true,false),(false,false,true),(true,true,false),
       (true,false,true),(true,true,true),(false,true,true)} := by decide
  rw [volume, hu]
  simp [prod_insert]
  rw [pow_succ, pow_two]
  exact h.trans_eq (by ring)

#print axioms cube_bound

def score (E : Box H → Prop) (A : Idx → Finset H) : ℝ :=
  pr (rect E A) ^ 10 / volume A ^ 3

theorem score_le (E : Box H → Prop) (A : Idx → Finset H) :
    score E A ≤ pr (rect E A) := by
  have hq := (pr_range (rect E A)).1
  rcases hq.eq_or_lt with he | hp
  · simp [score, ← he]
  have hv := (pow_pos hp 3).trans_le (cube_bound E A)
  rw [score, div_le_iff₀ (pow_pos hv 3)]
  calc
    _ = pr (rect E A) * (pr (rect E A)^3)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (cube_bound E A) _) hq

theorem maximize (E : Box H → Prop) :
    ∃ A : Idx → Finset H, pr E ^ 10 ≤ pr (rect E A) ∧
      ∀ A' : Idx → Finset H, score E A' ≤ score E A := by
  obtain ⟨A,_,hA⟩ := exists_max_image univ (score E)
    (univ_nonempty (α := Idx → Finset H))
  refine ⟨A,?_,fun A' => hA A' (mem_univ A')⟩
  have hd : dens (univ : Finset H) = 1 := by
    rw [dens_len, show len (univ : Finset H) = size H by simp [len, size]]
    exact div_self (size_pos H).ne'
  have he : rect E (fun _ => univ) = E := by
    ext u
    simp [rect]
  have h : score E (fun _ => univ) = pr E ^ 10 := by
    simp [score, volume, hd, he]
  exact h.ge.trans ((hA _ (mem_univ _)).trans (score_le E A))

theorem dens_pos {E : Box H → Prop} {A : Idx → Finset H}
    (hq : 0 < pr (rect E A)) (i : Idx) : 0 < dens (A i) := by
  apply hq.trans_le
  unfold dens
  rw [← pr_vertex (fun x => x ∈ A i) i]
  exact pr_mono fun _ h => h.2 i

def rel (S : Finset H) (P : H → Prop) : ℝ := dens (S.filter P) / dens S

theorem rel_nonneg (S : Finset H) (P : H → Prop) : 0 ≤ rel S P :=
  div_nonneg (dens_nonneg _) (dens_nonneg _)

def trim (A : Idx → Finset H) (i : Idx) (P Q : H → Prop) (j : Idx) : Finset H :=
  if j = base then (A base).filter P else if j = i then (A i).filter Q else A j

theorem trim_volume {A : Idx → Finset H} (hA : ∀ i, 0 < dens (A i))
    {i : Idx} (hi : i ≠ base) (P Q : H → Prop) :
    volume (trim A i P Q) = (rel (A base) P ^ 3 * rel (A i) Q) * volume A := by
  have hm : i ∈ univ.erase base := mem_erase.mpr ⟨hi, mem_univ _⟩
  have he : (∏ j ∈ (univ.erase base).erase i, dens (trim A i P Q j)) =
      ∏ j ∈ (univ.erase base).erase i, dens (A j) := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨hji, hj'⟩ := mem_erase.mp hj
    simp [trim, hji, (mem_erase.mp hj').1]
  rw [volume, volume, ← mul_prod_erase _ (fun j => dens (trim A i P Q j)) hm, he,
    ← mul_prod_erase _ (fun j => dens (A j)) hm]
  simp only [trim, hi, if_true, if_false, rel]
  have hb := hA base
  have hi' := hA i
  field_simp

theorem trim_mass {E : Box H → Prop} {A : Idx → Finset H}
    (hq : 0 < pr (rect E A)) (hm : ∀ A', score E A' ≤ score E A)
    {i : Idx} (hi : i ≠ base) (P Q : H → Prop) :
    pr (fun u => rect E A u ∧ P u.1 ∧ Q (vertex i u)) ^ 10 ≤
    pr (rect E A) ^ 10 * (rel (A base) P ^ 9 * rel (A i) Q ^ 3) := by
  let A' := trim A i P Q
  have h : pr (fun u => rect E A u ∧ P u.1 ∧ Q (vertex i u)) ≤ pr (rect E A') := by
    apply pr_mono
    rintro u ⟨hu,hp,ht⟩
    refine ⟨hu.1, fun j => ?_⟩
    unfold A' trim
    split
    next he =>
      subst j
      exact mem_filter.mpr ⟨hu.2 base, by simpa only [vertex_base] using hp⟩
    next =>
      split
      next he =>
        subst j
        exact mem_filter.mpr ⟨hu.2 i, ht⟩
      next => exact hu.2 j
  apply (pow_le_pow_left₀ (pr_range _).1 h 10).trans
  have ha := rel_nonneg (A base) P
  have hb := rel_nonneg (A i) Q
  rcases (pr_range (rect E A')).1.eq_or_lt with he | hp
  · rw [← he, zero_pow (by decide : 10 ≠ 0)]
    positivity
  have hv := (pow_pos hq 3).trans_le (cube_bound E A)
  have hv' := (pow_pos hp 3).trans_le (cube_bound E A')
  have hh := hm A'
  rw [score, score, div_le_div_iff₀ (pow_pos hv' 3) (pow_pos hv 3)] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hv 3)
  apply hh.trans_eq
  unfold A'
  rw [trim_volume (dens_pos hq) hi]
  ring

#print axioms maximize
#print axioms trim_mass
end Cyclic.Denom
end
