import ControlPeriodPoly

/-! A bounded representative, by four right corrections. A correction
at time j lies in level j and so preserves all the coordinate degrees.
Integrality at 0,1,2,3 suffices for the suspended lattice test. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord Coord.Resolution
set_option autoImplicit false
variable {d j : ℕ} {G : Model d} {p q : ℝ → Vec d}

def tri (x : ℝ) := x*(x-1)*(x-2)/6

def pick : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => id
  | 2 => bin
  | _ => tri

lemma pick_deg (hj : j ≤ 3) : realGrade.deg j (pick j) := by
  have h := realGrade.mul real_id (realGrade.sub real_id (realGrade.const 1))
  have h' := realGrade.mul h (realGrade.sub real_id (realGrade.const 2))
  interval_cases j
  · exact realGrade.const _
  · exact real_id
  · change realGrade.deg 2 (fun s => s*(s-1)/2)
    simpa only [div_eq_inv_mul] using realGrade.scale (2:ℝ)⁻¹ h
  change realGrade.deg 3 (fun s => s*(s-1)*(s-2)/6)
  simpa only [div_eq_inv_mul] using realGrade.scale (6:ℝ)⁻¹ h'

lemma pick_self (hj : j ≤ 3) : pick j (j:ℝ) = 1 := by
  interval_cases j <;> norm_num [pick,bin,tri]

lemma pick_earlier (hj : j ≤ 3) {i : ℕ} (hi : i < j) : pick j i = 0 := by
  interval_cases j <;> interval_cases i <;> norm_num [pick,bin,tri]

lemma pick_integer (hj : j ≤ 3) {i : ℕ} (hi : i ≤ 3) : IsZ (pick j i) := by
  have h2 : IsZ 2 := ⟨2, by norm_num⟩
  have h3 : IsZ 3 := ⟨3, by norm_num⟩
  interval_cases j <;> interval_cases i <;> norm_num [pick,bin,tri] <;>
    first | exact IsZ.zero | exact IsZ.one | exact h2 | exact h3

lemma correction (G : Model d) (j : ℕ) (x : Vec d) :
    ∃ a, integral a ∧ G.level j a ∧ ∀ i, j ≤ G.w i → |G.mul x a i| ≤ 1 := by
  by_cases h : 2 ≤ j
  · let a : Vec d := fun i => if j ≤ G.w i then ↑(-⌊x i⌋) else 0
    have ha : G.level j a := fun i hi => if_neg (not_le.mpr hi)
    refine ⟨a,?_,ha,?_⟩
    · intro i
      by_cases hi : j ≤ G.w i
      · exact ⟨_, if_pos hi⟩
      exact ⟨0,by simp [a,hi]⟩
    intro i hi
    have he : G.mul x a i = Int.fract (x i) := by
      rw [mul_high G _ (G.level_mono h ha)]
      simp [a,hi,Int.fract,sub_eq_add_neg]
    rw [he,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  obtain ⟨y,he,hy⟩ := G.fundamental x
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp he
  refine ⟨a,ha,G.level_mono (by omega) (G.level_one _),fun i _ => ?_⟩
  rw [abs_of_nonneg (hy i).1]
  exact (hy i).2.le

def Small (G : Model d) (p : ℝ → Vec d) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → ∀ i, j ≤ G.w i → |p j i| ≤ 1

lemma Regular.reduce_aux (hp : Regular G p) (k : ℕ) (hk : k ≤ 4) :
    ∃ q, Regular G q ∧ (∀ i : ℕ, i ≤ 3 → G.EquivMod (p i) (q i)) ∧ Small G q k := by
  induction k with
  | zero => exact ⟨p,hp,fun _ _ => .refl _,fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨q,hq,he,hs⟩ := ih (by omega)
    obtain ⟨a,ha,hl,ht⟩ := correction G k (q k)
    have hk' : k ≤ 3 := by omega
    have hf : Regular G (fun s => pick k s • a) := by
      intro i
      by_cases hi : G.w i < k
      · simp only [Pi.smul_apply,smul_eq_mul,hl i hi,mul_zero]
        exact realGrade.const _
      simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (a i)] using
        realGrade.mono (le_of_not_gt hi) (realGrade.scale (a i) (pick_deg hk'))
    refine ⟨_,hq.mul hf,fun i hi => ?_,fun j hj i hi => ?_⟩
    · exact (he i hi).trans (G.equiv_mul (int_scale ha (pick_integer hk' hi)) _)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with heq|hlt
    · subst j
      simpa only [pick_self hk',one_smul] using ht i hi
    simpa only [pick_earlier hk' hlt,zero_smul,Model.mul_zero] using hs j hlt i hi

def GridIntegral (γ : ℝ → Vec d) : Prop := ∀ i : ℕ, i ≤ 3 → integral (γ i)

theorem Regular.reduce (hp : Regular G p) :
    ∃ q γ, Regular G q ∧ Small G q 4 ∧ Regular G γ ∧ GridIntegral γ ∧
      ∀ s, G.mul (q s) (γ s) = p s := by
  obtain ⟨q,hq,he,hs⟩ := hp.reduce_aux 4 le_rfl
  exact ⟨q,_,hq,hs,hq.inv.mul hp,fun i hi => (he i hi).symm,fun _ => G.mul_inv_cancel _ _⟩

#print axioms correction
#print axioms Regular.reduce
end Cyclic.Control.Period
