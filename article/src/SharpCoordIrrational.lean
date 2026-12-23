import SharpCoordTime

/-! One velocity and a sequence of integer approximants, independent
of the test or the desired threshold. Baire's theorem avoids all
integer affine hyperplanes simultaneously. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Vertical Sparse
open scoped Classical
set_option autoImplicit false
variable {d p r : ℕ} {G : Model d}

open Filter Topology

private lemma label_surj {l : Z d} (hl : l ≠ 0) : Function.Surjective (pairing l) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hl
  have hn : (l i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  intro t
  have he : pairing l (axis i 1) = l i := by simp [pairing,axis]
  exact ⟨(t / (l i:ℝ)) • axis i 1,by rw [map_smul,he,smul_eq_mul,div_mul_cancel₀ _ hn]⟩

theorem exists_irrational (d : ℕ) :
    ∃ x : Vec d, ∀ l : Z d, l ≠ 0 → ∀ z : ℤ, pairing l x ≠ z := by
  let S := fun a : {l : Z d // l ≠ 0} × ℤ =>
    (pairing a.1.val) ⁻¹' ({(a.2:ℝ)}ᶜ : Set ℝ)
  have ho (a) : IsOpen (S a) :=
    isClosed_singleton.isOpen_compl.preimage (pairing a.1.val).continuous_of_finiteDimensional
  have hd (a) : Dense (S a) := (dense_compl_singleton _).preimage
    ((pairing a.1.val).isOpenMap_of_finiteDimensional (label_surj a.1.property))
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨x,fun l hl z => Set.mem_iInter.mp hx (⟨l,hl⟩,z)⟩

def approx (x : Vec d) (p : ℕ) := realZ (Ext.floorTuple ((p:ℝ) • x))

lemma approx_integral (x : Vec d) (p : ℕ) : integral (approx x p) := integral_realZ _

theorem approx_tendsto (x : Vec d) :
    Tendsto (fun p : ℕ => (p:ℝ)⁻¹ • approx x p) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have ht : Tendsto (fun p : ℕ => (p:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun p : ℕ => x i - (p:ℝ)⁻¹) atTop (𝓝 (x i)) := by
    simpa only [sub_zero] using tendsto_const_nhds (x := x i) |>.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    change x i - (p:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ * ↑⌊(p:ℝ)*x i⌋
    rw [le_inv_mul_iff₀ hp',mul_sub,mul_inv_cancel₀ hp'.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    change (p:ℝ)⁻¹ * ↑⌊(p:ℝ)*x i⌋ ≤ x i
    rw [inv_mul_le_iff₀ hp']
    exact Int.floor_le _

theorem approx_avoid {x : Vec d} {l : Z d} (hx : ∀ z : ℤ, pairing l x ≠ z) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ¬∃ z : ℤ, pairing l ((p:ℝ)⁻¹ • approx x p) = z := by
  have ht := ((pairing l).continuous_of_finiteDimensional.tendsto x).comp (approx_tendsto x)
  have hn : pairing l x ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z,hz⟩
    exact hx z hz.symm
  have he := ht.eventually (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.eventually_mem hn)
  obtain ⟨P,hP⟩ := eventually_atTop.mp he
  refine ⟨P,fun p hp => ?_⟩
  rintro ⟨z,hz⟩
  exact hP p hp ⟨z,hz.symm⟩

#print axioms exists_irrational
#print axioms approx_tendsto
#print axioms approx_avoid
end Cyclic.Sharp.Obstruction
