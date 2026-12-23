import SharpGowersDefs
import Theorem84

/-! Apply the sharp bounded-label theorem with no error generators, taking
the rank of the retained set of labels over the rationals. -/
noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open scoped Classical
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]


omit [Fintype H] [AddCommGroup H] in
theorem rank_image (L : Finset H) (q : H → Z d) {r : ℕ} (W : Fin r → VecQ d)
    (h : ∀ x ∈ L, ∃ z : Fin r → ℤ, rat (q x) = ∑ j, z j • W j) :
    rank (L.image q) ≤ r := by
  let M := Submodule.span ℚ (Set.range W)
  have he : Submodule.span ℚ (rat '' (L.image q : Set (Z d))) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show k ∈ L.image q from hk)
    obtain ⟨z,hz⟩ := h x hx
    rw [hz]
    exact M.sum_mem fun j _ => M.smul_of_tower_mem (z j) (Submodule.subset_span ⟨j,rfl⟩)
  exact (Submodule.finrank_mono he).trans
    ((finrank_range_le_card (R := ℚ) W).trans_eq (Fintype.card_fin _))

omit [Fintype H] in
theorem rat_delta (q : H → Z d) (u : Cube.Box H) :
    Cube.delta (fun x => rat (q x)) u = rat (Cube.delta q u) := by
  funext i
  simp [Cube.delta, Cube.alt, rat]

theorem log_eps_param (n : ℕ) :
    Real.logb 2 (2 * (2:ℝ)^n) = (n:ℝ) + 1 := by
  rw [← pow_succ', ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_add, Nat.cast_one]

theorem retained_rank :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {d n : ℕ}, 2 ≤ n →
    ∀ (A : H → Prop) (q : H → Z d), eps n ≤ Cube.pr (Cube.valid A q) →
    ∃ L : Finset H, eps (C*n) ≤ Cube.pr (· ∈ L) ∧
      (∀ x ∈ L, A x) ∧ rank (L.image q) ≤ C*n^2 := by
  obtain ⟨c,hc⟩ := Cyclic.theorem_8_4
  refine ⟨4*c+1,by omega,?_⟩
  intro H _ _ d n hn A q h
  let K := (2:ℝ)^n
  let P : Fin 0 → VecQ d := fun _ => 0
  let g := fun x => rat (q x)
  let M := 1 + (Cyclic.symbols A g : ℝ)
  have hk : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have he : size H^4/K ≤ num (fun u : Cube.Box H => Cube.internal A u ∧
      ∃ z : Fin 0 → ℤ, (∀ j, |(z j:ℝ)| ≤ 1) ∧ Cube.delta g u = ∑ j, z j • P j) := by
    rw [Cube.le_pr,Cube.box_size,eps,one_div,inv_mul_eq_div] at h
    apply h.trans
    refine num_mono fun u hu => ⟨hu.1,fun _ => 0, fun j => Fin.elim0 j, ?_⟩
    have hz : Cube.delta q u = 0 := (Cube.delta_zero _ _ _ _ _).mpr hu.2
    unfold g
    rw [rat_delta, hz]
    funext i
    simp [rat]
  obtain ⟨r,hr,W,L,hL,hq⟩ := hc H (VecQ d) A g 0 K M 1 P hk
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) le_rfl (le_add_of_nonneg_left zero_le_one) he
  refine ⟨L,?_,fun x hx => (hq x hx).1,?_⟩
  · have hnum : num (· ∈ L) = Cube.len L := by simp [num,Cube.len]
    rw [Cube.le_pr,hnum,eps,one_div,inv_mul_eq_div]
    apply le_trans _ hL
    unfold K
    rw [← pow_mul]
    apply div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.mul_comm n c,Nat.add_mul,Nat.mul_assoc]
    omega
  · apply le_trans (rank_image L q W (fun x hx => by
      obtain ⟨z,_,hz⟩ := (hq x hx).2; exact ⟨z,hz⟩))
    unfold K at hr
    rw [log_eps_param,Nat.cast_zero,zero_add] at hr
    have h1 : (n:ℝ) + 1 ≤ 2*n := by
      have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 := hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
      (Nat.cast_nonneg _))
    have ht : (r:ℝ) ≤ (4*(c:ℝ)+1)*(n:ℝ)^2 := by nlinarith only [h2,sq_nonneg (n:ℝ)]
    exact_mod_cast ht

#print axioms retained_rank
end Cyclic.Sharp.Select
