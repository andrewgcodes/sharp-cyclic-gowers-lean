import SharpDescentBasis

/-! Bounded dual vectors for an arbitrary integral row lattice.
At a pivot coordinate take a generator of the projected ideal in ℤ.
Round its pairings against the previously constructed dual columns by
subtracting integer multiples of their rows. This bounds the correction
to each column by one and changes only the new pivot coordinate. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open Module Finset
set_option autoImplicit false

variable {d e : ℕ} {S : Finset (Fin d)} {M : Submodule ℤ (Z d)} {j : Fin d}

def pair (y : VecQ d) : VecQ d →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i * y i
  map_add' a b := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

lemma pair_adjust (y z x : VecQ d) (a : ℚ) :
    pair (y - a • z) x = pair y x - a * pair z x := by
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mul_sub,mul_sum,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def unitDual (j : Fin d) (w : Z d) : VecQ d := Pi.single j (w j:ℚ)⁻¹

lemma pair_unit (j : Fin d) (w x : Z d) :
    pair (unitDual j w) (rat x) = (x j:ℚ) * (w j:ℚ)⁻¹ := by
  change (∑ i, (x i:ℚ) * (unitDual j w i)) = _
  rw [sum_eq_single j]
  · simp [unitDual]
  · intro i _ hij
    simp [unitDual,hij]
  · simp

structure Frame (M : Submodule ℤ (Z d)) (S : Finset (Fin d)) (e : ℕ) where
  row : Fin e → Z d
  col : Fin e → VecQ d
  mem : ∀ i, row i ∈ M
  generates : ∀ x ∈ M, ∃ a : Z e, (∑ i, a i • row i) = x
  dual : ∀ i k, pair (col k) (rat (row i)) = if i = k then 1 else 0
  bound : ∀ i k, |col i k| ≤ 1
  support : ∀ i k, k ∉ S → col i k = 0

lemma Frame.independent (B : Frame M S e) : LinearIndependent ℚ (fun i => rat (B.row i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he := congrArg (pair (B.col i)) ha
  simpa only [map_sum,map_smul,map_zero,B.dual,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true] using he

def vanish (M : Submodule ℤ (Z d)) (j : Fin d) : Submodule ℤ (Z d) :=
  M ⊓ LinearMap.ker (LinearMap.proj j : Z d →ₗ[ℤ] ℤ)

lemma mem_vanish (x : Z d) : x ∈ vanish M j ↔ x ∈ M ∧ x j = 0 := Iff.rfl

lemma pivot (h : ∃ x ∈ M, x j ≠ 0) :
    ∃ u ∈ M, u j ≠ 0 ∧ ∀ x ∈ M, ∃ a : ℤ, x j = a * u j := by
  let π : Z d →ₗ[ℤ] ℤ := LinearMap.proj j
  let I : Ideal ℤ := M.map π
  obtain ⟨u,hu,hg⟩ := Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem I)
  have he (x : Z d) (hx : x ∈ M) : ∃ a : ℤ, x j = a * u j := by
    have hh : π x ∈ I := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hh
    rw [← hg] at ha
    exact ⟨a,ha⟩
  refine ⟨u,hu,?_,he⟩
  intro hz
  obtain ⟨x,hx,hne⟩ := h
  obtain ⟨a,ha⟩ := he x hx
  exact hne (ha.trans (by rw [hz,mul_zero]))

lemma Frame.round (B : Frame (vanish M j) S e) (u : Z d) (hu : u ∈ M) :
    ∃ w ∈ M, w j = u j ∧ ∀ i, |pair (B.col i) (rat w)| ≤ 1 := by
  let a (i) := ⌊pair (B.col i) (rat u)⌋
  let v := ∑ i, a i • B.row i
  have hv : v ∈ vanish M j := (vanish M j).sum_mem (fun i _ => (vanish M j).smul_mem _ (B.mem i))
  obtain ⟨hv₁,hv₂⟩ := (mem_vanish v).mp hv
  refine ⟨u-v,M.sub_mem hu hv₁,by rw [Pi.sub_apply,hv₂,sub_zero],?_⟩
  intro i
  have he : pair (B.col i) (rat v) = (a i:ℚ) := by
    change pair (B.col i) (cast d v) = _
    simp only [v,map_sum,map_zsmul,zsmul_eq_mul (α := ℚ)]
    rw [sum_eq_single i]
    · change (a i:ℚ) * pair (B.col i) (rat (B.row i)) = _
      rw [B.dual,if_pos rfl,mul_one]
    · intro k _ hk
      change (a k:ℚ) * pair (B.col i) (rat (B.row k)) = _
      rw [B.dual,if_neg hk,mul_zero]
    · simp
  have hrat : rat (u-v) = rat u - rat v := map_sub (cast d) _ _
  rw [hrat,map_sub,he]
  change |Int.fract (pair (B.col i) (rat u))| ≤ 1
  exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le

#print axioms Frame.independent
#print axioms pivot
#print axioms Frame.round

end Cyclic.Sharp.Readout
