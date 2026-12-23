import SharpShortEscapeSkew

/-! Uniform simultaneous approximation of a bounded, nonzero real row
by an integer row after integer scaling. Scaling first into an annulus
keeps the approximating integer row nonzero. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Escape
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}

lemma normalize {q : Vec d} (hq : q ≠ 0) :
    ∃ m : ℕ, 1 ≤ ‖(m:ℝ) • q‖ ∧ ‖(m:ℝ) • q‖ ≤ 1 + ‖q‖ := by
  have hp := norm_pos_iff.mpr hq
  let m := ⌈1 / ‖q‖⌉₊
  refine ⟨m,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  have hh : (m:ℝ) ≤ 1 / ‖q‖ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  exact (mul_le_mul_of_nonneg_right hh hp.le).trans_eq (by
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul])

def digit (L : ℕ) (hL : 0 < L) (x : ℝ) : Fin L :=
  ⟨⌊(L:ℝ)*Int.fract x⌋₊,(Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))⟩

lemma digit_close {L : ℕ} (hL : 0 < L) {x y : ℝ} (h : digit L hL x = digit L hL y) :
    |Int.fract x - Int.fract y| ≤ 1 / L := by
  have h' := congrArg Fin.val h
  change ⌊(L:ℝ)*Int.fract x⌋₊ = ⌊(L:ℝ)*Int.fract y⌋₊ at h'
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((L:ℝ)*Int.fract x)
  have hy' := Nat.lt_floor_add_one ((L:ℝ)*Int.fract y)
  rw [h'] at hx hx'
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show (0:ℝ) < L by positivity)]
  rw [← abs_mul,abs_le]
  constructor <;> linarith

theorem dirichlet (q : Vec d) {L : ℕ} (hL : 0 < L) :
    ∃ (m : ℤ) (k : Z d), 1 ≤ |(m:ℝ)| ∧ |(m:ℝ)| ≤ (L:ℝ)^d ∧
      ‖(m:ℝ) • q - realZ k‖ ≤ 1 / L := by
  let D : Fin (L^d+1) → (Fin d → Fin L) := fun u i => digit L hL (u.val*q i)
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt D (by simp)
  let m := (u.val:ℤ) - v.val
  let k := fun i => ⌊(u.val:ℝ)*q i⌋ - ⌊(v.val:ℝ)*q i⌋
  have hp : 1 ≤ |m| := by rw [le_abs]; unfold m; omega
  have hb : |m| ≤ (L:ℤ)^d := by
    rw [← Nat.cast_pow,abs_le]
    unfold m
    omega
  refine ⟨m,k,by exact_mod_cast hp,by exact_mod_cast hb,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh := digit_close hL (x := u.val*q i) (y := v.val*q i) (congrFun he i)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,realZ,m,k,
    Int.cast_sub,Int.cast_natCast]
  simpa only [Int.fract,sub_mul,sub_sub_sub_comm] using hh

theorem approximate (d : ℕ) (R η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (Z d), (∀ k ∈ S, k ≠ 0) ∧
      ∀ q : Vec d, q ≠ 0 → ‖q‖ ≤ R →
        ∃ k ∈ S, ∃ m : ℤ, ‖(m:ℝ) • q - realZ k‖ ≤ η := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (1 / η))
  have hp : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith [le_max_left 1 (1/η)])
  have hδ : 1 / (L:ℝ) < 1 := (div_lt_one (by positivity)).mpr ((le_max_left _ _).trans_lt hL)
  have hδ' : 1 / (L:ℝ) < η := (div_lt_comm₀ (by positivity) hη).mpr
    ((le_max_right _ _).trans_lt hL)
  let N : ℤ := ⌈(L:ℝ)^d * (1+R) + 1⌉
  let S : Finset (Z d) := Fintype.piFinset (fun _ => Finset.Icc (-N) N)
  refine ⟨S.erase 0,fun _ h => (mem_erase.mp h).1,?_⟩
  intro q hq hR
  obtain ⟨u,hu,hu'⟩ := normalize hq
  let y := (u:ℝ) • q
  obtain ⟨m,k,hm,hm',he⟩ := dirichlet y hp
  have hk : k ≠ 0 := by
    intro h
    rw [h,show realZ (0 : Z d) = 0 by ext; simp [realZ],sub_zero,norm_smul,Real.norm_eq_abs] at he
    exact (he.trans_lt hδ).not_ge (one_le_mul_of_one_le_of_one_le hm hu)
  have hb : ‖realZ k‖ ≤ (N:ℝ) := by
    have hy : ‖(m:ℝ) • y‖ ≤ (L:ℝ)^d * (1+R) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hm' (hu'.trans (by linarith)) (norm_nonneg _) (by positivity)
    have ht := norm_sub_le ((m:ℝ) • y) ((m:ℝ) • y - realZ k)
    rw [sub_sub_cancel] at ht
    exact (ht.trans (add_le_add hy (he.trans hδ.le))).trans (Int.le_ceil _)
  refine ⟨k,mem_erase.mpr ⟨hk,Fintype.mem_piFinset.mpr ?_⟩,m*u,?_⟩
  · intro i
    have hi := (norm_le_pi_norm (realZ k) i).trans hb
    rw [realZ,Real.norm_eq_abs,← Int.cast_abs] at hi
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hi : |k i| ≤ N))
  · rw [Int.cast_mul,Int.cast_natCast,mul_smul]
    exact he.trans hδ'.le

lemma dot_bound {v x : Vec d} {η : ℝ} (hv : ‖v‖ ≤ η) (hx : ‖x‖ ≤ 1) :
    |v ⬝ᵥ x| ≤ d*η := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => η) (fun i _ => ?_)).trans_eq (by simp)
  rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm x i).trans hx)).trans
    ((norm_le_pi_norm v i).trans hv)

#print axioms dirichlet
#print axioms approximate
end Cyclic.Sharp.Balance.Escape
end
