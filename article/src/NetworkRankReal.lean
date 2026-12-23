import NetworkRankProject
import GowersRank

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

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def embed (d : ℕ) : Q d →ₗ[ℚ] E d where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    change ((x i + y i : ℚ) : ℝ) = (x i : ℝ) + (y i : ℝ)
    exact Rat.cast_add _ _
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro i
    change ((c * x i : ℚ) : ℝ) = c • (x i : ℝ)
    rw [Rat.cast_mul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]

def realMap (F : Map d (Q k)) : (Fin d → ℝ) →ₗ[ℝ] E k :=
  Fintype.linearCombination ℝ (fun i => embed k (F (std d i)))

lemma realMap_apply (F : Map d (Q k)) (x : Q d) :
    realMap F (fun i => (x i:ℝ)) = embed k (F x) := by
  have h := congrArg (fun z => embed k (F z)) (read_std x)
  simpa only [read,realMap,Fintype.linearCombination_apply,map_sum,map_smul,
    Rat.cast_smul_eq_qsmul] using h

lemma realMap_range (F : Map d (Q k)) :
    Module.finrank ℝ (LinearMap.range (realMap F)) ≤ d :=
  (realMap F).finrank_range_le.trans_eq (by rw [Module.finrank_pi,Fintype.card_fin])

lemma embed_mem (F : Map d (Q k)) (x : Q d) :
    embed k (F x) ∈ LinearMap.range (realMap F) :=
  ⟨_,realMap_apply _ _⟩

variable {ι : Type} {v : ι → Vec k} (p : Short.Pivot v n)

def coord (i : Fin p.k) : E k →ₗ[ℝ] ℝ :=
  (Fintype.linearCombination ℝ (fun j => (p.C j i:ℝ))).comp
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap

lemma coord_apply (i j : Fin p.k) :
    coord p i (embed k (rat (v (p.row j)))) = if j = i then (p.D:ℝ) else 0 := by
  have h := congrArg (fun M : Matrix (Fin p.k) (Fin p.k) ℤ => (M j i : ℝ)) p.R_mul_C
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,Int.cast_zero,
    mul_ite,mul_one,mul_zero] at h
  rw [coord,LinearMap.comp_apply,Fintype.linearCombination_apply]
  change (∑ t, ((↑(v (p.row j) t):ℚ):ℝ) * (p.C t i:ℝ)) = _
  simp only [Rat.cast_intCast]
  exact h

lemma independent :
    LinearIndependent ℝ (fun i => embed k (rat (v (p.row i)))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have h₁ := congrArg (coord p i) h
  simp only [map_sum,map_smul,coord_apply,smul_eq_mul,mul_ite,mul_zero,map_zero,
    sum_ite_eq',mem_univ,if_true] at h₁
  exact (mul_eq_zero.mp h₁).resolve_right (Nat.cast_ne_zero.mpr p.D_pos.ne')

lemma pivot_le {W : Submodule ℝ (E k)} (hw : ∀ i, embed k (rat (v i)) ∈ W) :
    p.k ≤ Module.finrank ℝ W := by
  have hs : Submodule.span ℝ (Set.range (fun i => embed k (rat (v (p.row i))))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw _
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card (independent p),Fintype.card_fin] at h
  exact h

/-- Compress all short rational vectors whose real images meet the rank
constraint, by a single minor in their integral numerators. -/
theorem compress (hn : 2 ≤ n) (hk : k ≤ n) (W : Submodule ℝ (E k)) (D : Map k V) :
    ∃ r ≤ Module.finrank ℝ W, ∃ P : Fin r → V,
      ∀ x : Q k, SmallVec (2^n) x → embed k x ∈ W → Box (2^(n^6)) P (D x) := by
  let S := {c : Vec k | Small (2^n) c ∧ embed k (rat c) ∈ W}
  obtain ⟨b⟩ := Short.exists_pivot (fun c : S => c.val) (fun c => c.property.1)
  let P := fun i => D (rat (b.row i).val)
  refine ⟨b.k,pivot_le b (fun i => i.property.2),P,?_⟩
  rintro x ⟨q,c,hq,hq',hc,he⟩ hx
  have hmem : c ∈ S := by
    refine ⟨hc,?_⟩
    change embed k (Short.rat c) ∈ W
    rw [← he,map_smul,← Rat.cast_smul_eq_qsmul ℝ]
    exact W.smul_mem _ hx
  have hb := Short.bound_le hn hk (le_refl (2^n))
  have h₁ : q*b.D ≤ 2^(n^6) := by
    apply (Nat.mul_le_mul hq' (b.D_le.trans (Short.height_le_bound.trans hb))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (plus_bound hn (Nat.le_self_pow (by decide) n) le_rfl)
  refine ⟨q*b.D,b.coeff c,Nat.mul_pos hq b.D_pos,h₁,
    fun i => (b.coeff_le _ hc i).trans (hb.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by omega) (by decide)))),?_⟩
  have hr := b.reconstruct_map D c (Submodule.subset_span (Set.mem_range_self (⟨c,hmem⟩ : S)))
  rw [mul_comm,mul_smul,← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ q,he]
  simp only [Nat.cast_smul_eq_nsmul,Int.cast_smul_eq_zsmul] at hr
  exact hr

#print axioms independent
#print axioms compress

end RankBound
end Cyclic.Network
end
