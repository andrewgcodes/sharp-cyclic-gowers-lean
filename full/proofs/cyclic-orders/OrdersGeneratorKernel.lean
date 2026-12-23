import OrdersGeneratorFrame
import OrdersDenomNearFourQuot

/-! Record both the original group element and an approximate
coordinate lift. The small kernel is removed only on the real
component. Integral recovery keeps torsion in the original group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour.Anchor (realZ realZ_bound Z)
open Module
variable {G : Type} [AddCommGroup G] {m K : ℕ}

def relations (u : Fin m → G) (p : ℕ) : Set (Vec m) :=
  {v | ∃ z : Z m, read u z = 0 ∧ (∀ i, (z i).natAbs ≤ p) ∧ realZ z = v}

def space (u : Fin m → G) (p : ℕ) := Submodule.span ℝ (relations u p)

lemma rounding {u : Fin m → G} {p : ℕ} {v : Vec m} (hv : v ∈ space u p) :
    ∃ a : Z m, read u a = 0 ∧ ‖v-realZ a‖ ≤ (m:ℝ)*p := by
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
    exact sum_eq_zero fun i _ => by rw [map_zsmul,hz i,smul_zero]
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


def graph (u : Fin m → G) (p : ℕ) : AddSubgroup (G × Vec m) where
  carrier := {w | ∃ z : Z m, read u z = w.1 ∧ w.2-realZ z ∈ space u p}
  zero_mem' := ⟨0,map_zero _,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    refine ⟨x+y,by rw [map_add,hx,hy];rfl,?_⟩
    rw [Prod.snd_add,map_add,add_sub_add_comm]
    exact (space u p).add_mem ha hb
  neg_mem' := by
    rintro a ⟨x,hx,ha⟩
    refine ⟨-x,by rw [map_neg,hx];rfl,?_⟩
    rw [Prod.snd_neg,map_neg,show -a.2 - -realZ x = -(a.2-realZ x) by abel]
    exact (space u p).neg_mem ha

def cls (u : Fin m → G) (p : ℕ) (w : G → Vec m) (e : G) :=
  QuotientAddGroup.mk' (graph u p) (e,w e)

theorem kill {u : Fin m → G} {p d : ℕ} {w : G → Vec m} {e : G} {z : Z m}
    (he : d • e = read u z) (hz : d • w e = realZ z) : d • cls u p w e = 0 := by
  rw [cls,← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  exact ⟨z,he.symm,by change d • w e-realZ z ∈ _; rw [hz,sub_self]; exact zero_mem _⟩

theorem recover {u : Fin m → G} {p d : ℕ} {w : G → Vec m} {e : G}
    (he : d • cls u p w e = 0) (hw : ‖w e‖ ≤ K) :
    ∃ z : Z m, (∀ i, (z i).natAbs ≤ d*K + m*p) ∧ d • e = read u z := by
  rw [cls,← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at he
  obtain ⟨z,hz,h⟩ := he
  change d • w e-realZ z ∈ space u p at h
  obtain ⟨a,ha,hs⟩ := rounding h
  refine ⟨z+a,?_,by rw [map_add,ha,add_zero];exact hz.symm⟩
  have ht : ‖realZ (z+a)‖ ≤ ((d*K+m*p:ℕ):ℝ) := by
    rw [map_add,show realZ z+realZ a = d • w e - (d • w e - realZ z - realZ a) by abel]
    push_cast
    apply (norm_sub_le _ _).trans
    exact add_le_add ((norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))) hs
  intro i
  have hh := (norm_le_pi_norm _ i).trans ht
  change ‖((z+a) i:ℝ)‖ ≤ _ at hh
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
  exact Nat.cast_le.mp hh

#print axioms recover
end Cyclic.Orders.Joint.Short
end
