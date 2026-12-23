import OrdersDenomNearFourFrame
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The relation space is spanned by the short integer relations.
Quotienting by their real span gives regularity. Rounding on an
independent sublist of those same relations gives bounded integral lifts. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset Module
open scoped Classical Pointwise
set_option autoImplicit false

variable {m d p : ℕ}

def realZ : Z m →ₗ[ℤ] Vec m where
  toFun z i := (z i : ℝ)
  map_add' := by intro x y; ext; simp
  map_smul' := by intro a x; ext; simp

lemma realZ_bound {z : Z m} {b : ℕ} (hz : ∀ i, (z i).natAbs ≤ b) :
    ‖realZ z‖ ≤ (b:ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr ?_
  intro i
  change ‖(z i:ℝ)‖ ≤ _
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (hz i)

def relations (u : Fin m → Z d) (p : ℕ) : Set (Vec m) :=
  {v | ∃ z : Z m, read u z = 0 ∧ (∀ i, (z i).natAbs ≤ p) ∧ realZ z = v}

def space (u : Fin m → Z d) (p : ℕ) : Submodule ℝ (Vec m) :=
  Submodule.span ℝ (relations u p)

abbrev E (u : Fin m → Z d) (p : ℕ) := Vec m ⧸ space u p

instance closed_space (u : Fin m → Z d) (p : ℕ) : IsClosed (space u p : Set (Vec m)) :=
  (space u p).closed_of_finiteDimensional

def project (u : Fin m → Z d) (p : ℕ) : Z m →ₗ[ℤ] E u p :=
  ((space u p).mkQ.restrictScalars ℤ).comp realZ

def lattice (u : Fin m → Z d) (p : ℕ) : Submodule ℤ (E u p) :=
  (project u p).range

variable {u : Fin m → Z d}

lemma project_mem (u : Fin m → Z d) (p : ℕ) (z : Z m) : project u p z ∈ lattice u p := ⟨z,rfl⟩

lemma project_le (u : Fin m → Z d) (p : ℕ) {z : Z m} {b : ℕ}
    (hz : ∀ i, (z i).natAbs ≤ b) : ‖project u p z‖ ≤ (b:ℝ) :=
  (Submodule.Quotient.norm_mk_le (space u p) (realZ z)).trans (realZ_bound hz)

lemma kill {z : Z m} (hz : read u z = 0) (h : ∀ i, (z i).natAbs ≤ p) :
    project u p z = 0 :=
  (Submodule.Quotient.mk_eq_zero (space u p)).mpr
    (Submodule.subset_span (show realZ z ∈ relations u p from ⟨z,hz,h,rfl⟩))

def readReal (u : Fin m → Z d) := Fintype.linearCombination ℝ (fun i => realZ (u i))

lemma read_cast (u : Fin m → Z d) (z : Z m) : readReal u (realZ z) = realZ (read u z) := by
  rw [read_apply,map_sum,readReal,Fintype.linearCombination_apply]
  exact sum_congr rfl fun i _ => by rw [map_zsmul]; exact Int.cast_smul_eq_zsmul ℝ _ _

lemma space_le (u : Fin m → Z d) (p : ℕ) : space u p ≤ LinearMap.ker (readReal u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,_,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,read_cast,hz,map_zero]

lemma read_equal {x y : Z m} (h : project u p x = project u p y) : read u x = read u y := by
  have hxy : realZ x - realZ y ∈ space u p := (Submodule.Quotient.eq _).mp h
  have he := LinearMap.mem_ker.mp (space_le u p hxy)
  rw [map_sub,read_cast,read_cast,sub_eq_zero] at he
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun he i)

lemma round {v : Vec m} (hv : v ∈ space u p) :
    ∃ a : Z m, project u p a = 0 ∧ ‖v-realZ a‖ ≤ (m:ℝ)*p := by
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℝ (relations u p)
  let _ := hi.finite
  let _ := Fintype.ofFinite ↥s
  have hcard : Fintype.card ↥s ≤ m := by
    simpa only [Vec,finrank_pi,Fintype.card_fin] using hi.fintype_card_le_finrank
  have hv' : v ∈ Submodule.span ℝ (Set.range (Subtype.val : ↥s → Vec m)) := by
    rw [Subtype.range_val,hspan]
    exact hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv'
  choose z hz hb he using fun i : ↥s => hs i.property
  refine ⟨∑ i, ⌊c i⌋ • z i,?_,?_⟩
  · rw [map_sum]
    exact sum_eq_zero fun i _ => by rw [map_zsmul,kill (hz i) (hb i),smul_zero]
  rw [← hc,map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hle (i : ↥s) (_ : i ∈ univ) : ‖c i • i.val - realZ (⌊c i⌋ • z i)‖ ≤ (p:ℝ) := by
    rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,he i,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one (c i)])).trans
      (by rw [← he i]; exact realZ_bound (hb i))
  refine (sum_le_sum hle).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

lemma lift_small {x : E u p} (hx : x ∈ lattice u p) {R : ℕ} (hr : ‖x‖ ≤ R) :
    ∃ z : Z m, project u p z = x ∧ ∀ i, (z i).natAbs ≤ R+1+m*p := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨v,he,hv⟩ := Submodule.Quotient.norm_mk_lt (project u p w) (by norm_num : (0:ℝ)<1)
  have hsub : realZ w - v ∈ space u p := (Submodule.Quotient.eq _).mp he.symm
  obtain ⟨a,ha,hb⟩ := round hsub
  refine ⟨w-a,by rw [map_sub,ha,sub_zero],?_⟩
  have ht : ‖realZ (w-a)‖ ≤ ((R+1+m*p:ℕ):ℝ) := by
    rw [map_sub,show realZ w-realZ a = v+(realZ w-v-realZ a) by abel]
    push_cast
    exact (norm_add_le _ _).trans (add_le_add
      (hv.le.trans (add_le_add_left hr _)) hb)
  intro i
  have hh := (norm_le_pi_norm _ i).trans ht
  change ‖((w-a) i:ℝ)‖ ≤ _ at hh
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
  exact Nat.cast_le.mp hh

lemma discrete (u : Fin m → Z d) (p : ℕ) (R : ℝ) :
    {x : E u p | x ∈ lattice u p ∧ ‖x‖ ≤ R}.Finite := by
  refine ((box m (⌈R⌉₊ + 1 + m*p)).finite_toSet.image (project u p)).subset ?_
  rintro x ⟨hx,hr⟩
  obtain ⟨z,hz,hb⟩ := lift_small hx (hr.trans (Nat.le_ceil R))
  exact ⟨z,mem_box.mpr hb,hz⟩

#print axioms read_equal
#print axioms lift_small
#print axioms discrete
end Cyclic.Orders.NearFour.Anchor
end
