import OrdersNetworkDropMax
import SharpDenomGaugeReal

/-! Rational slope bounds persist on every finite rational subspace of
the real ambient space. Apply a rational functional to each scalar entry
and split off its kernel, repeating until no directions remain. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] {α : ℝ}
open Sharp.Vertical (realSpace realSpace_finrank realQ)
open Sharp (VecQ)
open Coord (Vec)

def restrict (U : Submodule ℚ (VecQ m)) := (realSpace U).restrictScalars ℚ

def row (φ : ℝ →ₗ[ℚ] ℚ) : Vec m →ₗ[ℚ] VecQ m :=
  LinearMap.pi fun j => φ.comp (LinearMap.proj j)

lemma row_mem (φ : ℝ →ₗ[ℚ] ℚ) (U : Submodule ℚ (VecQ m)) :
    (restrict U).map (row φ) ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ realSpace U at hx
  have ht : ∀ c : ℝ, row φ (c • x) ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x he =>
      obtain ⟨y,hy,rfl⟩ := he
      intro c
      have he : row φ (c • realQ y) = φ c • y := by
        funext j
        change φ (c * (y j:ℝ)) = φ c * y j
        rw [mul_comm,← Rat.smul_def,map_smul,smul_eq_mul,mul_comm]
      rw [he]
      exact U.smul_mem _ hy
    | zero => simp
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add,map_add]
      exact U.add_mem (hx _) (hy _)
    | smul a x _ hx =>
      intro c
      rw [smul_smul]
      exact hx _
  simpa using ht 1

lemma row_cut (L : Submodule ℚ (Vec m)) (hl : L ≠ ⊥) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, L ⊓ (row (m := m) φ).ker < L := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx'
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (show x j ≠ 0 from hj)
  refine ⟨φ,lt_of_le_of_ne inf_le_left ?_⟩
  intro h
  have hh : x ∈ L ⊓ (row (m := m) φ).ker := h.symm ▸ hx
  exact hφ (congrFun (LinearMap.mem_ker.mp hh.2) j)

lemma row_step (L : Submodule ℚ (Vec m)) [FiniteDimensional ℚ L]
    (φ : ℝ →ₗ[ℚ] ℚ) (U : Submodule ℚ (VecQ m)) :
    finrank ℚ ↥(L ⊓ restrict U) ≤
      finrank ℚ ↥(L.map (row φ) ⊓ U) + finrank ℚ ↥((L ⊓ (row φ).ker) ⊓ restrict U) := by
  let _ := Submodule.finiteDimensional_of_le
    (show L ⊓ restrict U ≤ L from inf_le_left)
  have h := split_rank (row φ) (L ⊓ restrict U)
  rw [inf_right_comm] at h
  rw [← h]
  exact Nat.add_le_add_right (Submodule.finrank_mono
    ((Submodule.map_inf_le _).trans (inf_le_inf le_rfl (row_mem φ U)))) _

theorem Slope.finite [Nonempty ι] {U : ι → Submodule ℚ (VecQ m)} (h : Slope U α)
    (L : Submodule ℚ (Vec m)) [FiniteDimensional ℚ L] :
    (𝔼 i, (finrank ℚ ↥(L ⊓ restrict (U i)):ℝ)) ≤ α * finrank ℚ L := by
  suffices ∀ n : ℕ, ∀ S : Submodule ℚ (Vec m), ∀ [FiniteDimensional ℚ S],
      finrank ℚ S ≤ n →
      (𝔼 i, (finrank ℚ ↥(S ⊓ restrict (U i)):ℝ)) ≤ α * finrank ℚ S from this _ L le_rfl
  intro n
  induction n with
  | zero =>
    intro S _ hs
    have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    rw [finrank_bot,Nat.cast_zero,mul_zero]
    exact expect_le univ_nonempty fun i _ => by rw [bot_inf_eq,finrank_bot,Nat.cast_zero]
  | succ n ih =>
    intro S _ hs
    by_cases hz : S = ⊥
    · subst S
      rw [finrank_bot,Nat.cast_zero,mul_zero]
      exact expect_le univ_nonempty fun i _ => by rw [bot_inf_eq,finrank_bot,Nat.cast_zero]
    obtain ⟨φ,hφ⟩ := row_cut S hz
    let _ := Submodule.finiteDimensional_of_le hφ.le
    have hk := ih _ (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hφ).trans_le hs))
    have ht := add_le_add (h (S.map (row φ))) hk
    rw [← expect_add_distrib,← mul_add,← Nat.cast_add,split_rank] at ht
    exact (expect_le_expect (fun i _ => Nat.cast_le.mpr (row_step S φ (U i)) |>.trans_eq
      (Nat.cast_add _ _))).trans ht

#print axioms Slope.finite
end Cyclic.Orders.Drop
end
