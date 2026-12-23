import SharpControlKernel
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! The subgroup obtained by adjoining the real kernel to the source
lattice is closed. Its image modulo the target lattice is already
obtained on a bounded set of integral points. -/
noncomputable section
namespace Cyclic.Sharp.Transfer.Filtered
open Coord Finset
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  (h : Filtered G J φ)
include h

lemma integer_cell (hs : ScaledAxes φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, integral x → ∃ y, integral y ∧ ‖y‖ ≤ R ∧ J.EquivMod (φ x) (φ y) := by
  choose m hm hφ using hs
  let R := ∑ i, (m i : ℝ)
  have hR : 0 ≤ R := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmR (i : Fin d) : (m i : ℝ) ≤ R :=
    single_le_sum (f := fun j => (m j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  refine ⟨R,hR,fun x hx => ?_⟩
  have aux (k : ℕ) (hk : k ≤ d) :
      ∃ y, integral y ∧ J.EquivMod (φ x) (φ y) ∧ ∀ i : Fin d, i.val < k → |y i| ≤ R := by
    induction k with
    | zero => exact ⟨x,hx,.refl _,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨z,hi,he,hz⟩ := ih (by omega)
      let i : Fin d := ⟨k,hk⟩
      let a := axis i ((m i : ℝ) * ↑(-⌊z i / m i⌋))
      have ha : integral (φ a) := h.axis_multiple (hφ i) _
      have ha' : integral a := by
        simpa only [Int.cast_mul, Int.cast_natCast] using axis_int i ((m i:ℤ)*(-⌊z i / m i⌋))
      refine ⟨G.mul z a,G.mul_integral hi ha',?_,?_⟩
      · rw [h.mul]
        exact he.trans (J.equiv_mul ha _)
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ hj
      have heq : G.mul z a j = z j + a j :=
        G.mul_low (G.level_one z) (G.axis_level _ _) j
          (by have := G.sorted hji;omega)
      rw [heq]
      rcases hji.eq_or_lt with h'|h'
      · subst j
        have hp : 0 < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
        have hv : z i + a i = (m i : ℝ) * Int.fract (z i / m i) := by
          simp only [a,axis_self,Int.cast_neg,Int.fract,mul_sub,mul_div_cancel₀ _ hp.ne']
          ring
        rw [hv,abs_of_nonneg (mul_nonneg hp.le (Int.fract_nonneg _))]
        exact (mul_le_of_le_one_right hp.le (Int.fract_lt_one _).le).trans (hmR i)
      rw [show a j = 0 from if_neg h'.ne,add_zero]
      exact hz j h'
  obtain ⟨y,hi,he,hy⟩ := aux d le_rfl
  exact ⟨y,hi,(pi_norm_le_iff_of_nonneg hR).mpr (fun i =>
    (Real.norm_eq_abs _).le.trans (hy i i.isLt)),he⟩

/-- The full preimage of the image of the source lattice. -/
def subgroup (h : Filtered G J φ) : Subgroup G.Point where
  carrier := {g | ∃ b, integral b ∧ φ (G.ofVec.symm g) = φ b}
  one_mem' := ⟨0,integral_zero,rfl⟩
  mul_mem' := by
    rintro x y ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    refine ⟨_,G.mul_integral ha hb,?_⟩
    change φ (G.mul (G.ofVec.symm x) (G.ofVec.symm y)) = _
    rw [h.mul,he,hf,h.mul]
  inv_mem' := by
    rintro x ⟨a,ha,he⟩
    refine ⟨_,G.inv_integral ha,?_⟩
    change φ (G.inv (G.ofVec.symm x)) = _
    rw [h.inv,he,h.inv]

lemma contains_lattice : G.lattice ≤ h.subgroup :=
  fun x hx => ⟨G.ofVec.symm x,hx,rfl⟩

lemma compact_lattice_image (hc : Continuous φ) (hs : ScaledAxes φ) :
    IsCompact ((J.project ∘ φ) '' {x | integral x}) := by
  obtain ⟨R,_,he⟩ := h.integer_cell hs
  let K := Metric.closedBall (0 : Vec d) R ∩ {x | integral x}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_integral
  have heq : (J.project ∘ φ) '' {x | integral x} = (J.project ∘ φ) '' K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hR,hxy⟩ := he x hx
      exact ⟨y,⟨by simpa [Metric.mem_closedBall] using hR,hy⟩,(J.project_eq.mpr hxy).symm⟩
    exact Set.image_mono Set.inter_subset_right
  rw [heq]
  exact hK.image (J.project_continuous.comp hc)

theorem subgroup_closed (hc : Continuous φ) (hs : ScaledAxes φ)
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y) :
    IsClosed (h.subgroup : Set G.Point) := by
  let p := J.project ∘ φ
  have he : (h.subgroup : Set G.Point) =
      (p ∘ G.ofVec.symm) ⁻¹' (p '' {x | integral x}) := by
    ext z
    constructor
    · rintro ⟨b,hb,hz⟩
      exact ⟨b,hb,congrArg J.project hz.symm⟩
    rintro ⟨b,hb,hz⟩
    have hz' : J.EquivMod (φ b) (φ (G.ofVec.symm z)) := J.project_eq.mp hz
    have hi : integral (φ (G.mul (G.inv b) (G.ofVec.symm z))) := by rw [h.mul,h.inv];exact hz'
    obtain ⟨y,hy,hby⟩ := hd _ hi
    refine ⟨G.mul b y,G.mul_integral hb hy,?_⟩
    rw [h.mul,← hby,← h.mul,G.mul_inv_cancel]
  rw [he]
  exact (h.compact_lattice_image hc hs).isClosed.preimage
    (show Continuous (p ∘ G.ofVec.symm) from J.project_continuous.comp hc)

#print axioms integer_cell
#print axioms subgroup_closed
end Cyclic.Sharp.Transfer.Filtered
