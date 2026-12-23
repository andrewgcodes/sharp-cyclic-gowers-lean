import OrdersMomentsConstant
import OrdersMomentsIsolate

/-! Base application. A kth derivative lying in a fixed integral box
on most cubes gives a common primitive, with no residual finite tag. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d B : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

def read (u : Fin d → ℝ) : (Fin d → ℝ) →+ ℝ where
  toFun v := ∑ j, v j * u j
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,sum_add_distrib]

lemma read_cast (u : Fin d → ℝ) (w : Row d) :
    read u (castRow w) = ∑ j, w j • u j := by
  simp [read,castRow,zsmul_eq_mul]

def loss (k : ℕ) (η : ℝ) := η + repairCost k * (3*η)

structure BaseSmall (k : ℕ) (η : ℝ) : Prop where
  cochain : k * (volume k * (3*η)) ≤ threshold k
  correct : volume k * (k * loss k η) ≤ 1/4

lemma select_row {f : H → ℝ} {u : Fin d → ℝ} {η : ℝ}
    (h : pr (fun c : Params k H => ¬(box u).holds B (diff univ f c)) ≤ η) :
    ∃ r : Params k H → Row d, (∀ c j, (r c j).natAbs ≤ B) ∧
      pr (fun c => ¬coherent f ((read u).comp (castHom d)) r c) ≤ η := by
  have he (c : Params k H) : ∃ w : Row d, (∀ j, (w j).natAbs ≤ B) ∧
      ((box u).holds B (diff univ f c) → diff univ f c = read u (castRow w)) := by
    by_cases hc : (box u).holds B (diff univ f c)
    · obtain ⟨w,hw,hv⟩ := hc
      exact ⟨w,hw,fun _ => hv.trans (read_cast u w).symm⟩
    · exact ⟨0,by simp,fun h' => (hc h').elim⟩
  choose r hr hgood using he
  exact ⟨r,hr,(pr_mono fun c hc he' => hc (hgood c he')).trans h⟩

theorem tag_free {f : H → ℝ} {u : Fin d → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : pr (fun c : Params k H => ¬(box u).holds B (diff univ f c)) ≤ η)
    (hs : BaseSmall k η) :
    ∃ (D : ℕ) (v : H → Fin d → ℝ) (a : ℝ), 0 < D ∧ D ≤ Short.height d (rowBound 0 B) ∧
      (∀ x j, |v x j| ≤ volume k * (volume k * (projectBound 0 d B : ℝ))) ∧
      (∀ c : Params k H, ∃ z : Row d, diff univ v c = castRow z) ∧
      pr (fun x => f x ≠ a + (∑ j, v x j * u j) / D) ≤ 2 * loss k η := by
  obtain ⟨r,hr,hgood⟩ := select_row h
  let T := (read u).comp (castHom d)
  let G := coherentSplit f T r
  obtain ⟨D⟩ := remove (a := constArray r) (e := 0) G (fun c _ _ => hr c)
  have hb (c) (j) : |((D.L ∘ r) c j : ℝ)| ≤ (projectBound 0 d B : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (D.size (r c) (hr c) j)
  obtain ⟨v,hv,hd,he⟩ := integer_cochain (by positivity) (constant_approx D hgood)
    (Nat.cast_nonneg _) hb hs.cochain
  let g := (D.D : ℤ) • f - (read u) ∘ v
  have hg : pr (fun c : Params k H => diff univ g c ≠ 0) ≤ loss k η := by
    refine combine hgood he ?_
    intro c hc hh
    have h₁ : diff univ f c = T (r c) := not_not.mp hc
    have h₂ : diff univ v c = castRow (D.L (r c)) := not_not.mp hh
    have hx : diff univ ((D.D : ℤ) • f) c = (D.D : ℤ) • diff univ f c := by
      simp only [diff,signed,Pi.smul_apply,smul_sum]
      exact sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [not_not]
    unfold g
    rw [diff_sub,hx,diff_map,h₁,h₂,sub_eq_zero,zsmul_eq_mul,Int.cast_natCast]
    exact (constant_preserved f T r D (r c)).symm
  have hpos : 0 ≤ loss k η := add_nonneg hη (mul_nonneg (repairCost_pos k).le (by positivity))
  have ht := (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg k) hpos) (volume_one k)).trans
    hs.correct
  obtain ⟨a,ha⟩ := real_scalar_constant hg ht (hs.correct.trans_lt (by norm_num))
  refine ⟨D.D,v,a/D.D,D.positive,D.height,hv,hd,?_⟩
  refine (pr_mono ?_).trans ha
  intro x hx heq
  apply hx
  have hp : (D.D : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
  change (D.D : ℤ) • f x - (∑ j, v x j * u j) = a at heq
  rw [zsmul_eq_mul,Int.cast_natCast] at heq
  rw [← add_div,eq_div_iff hp,mul_comm]
  exact (sub_eq_iff_eq_add.mp heq)

#print axioms tag_free
end Cyclic.Orders.Moments
end
