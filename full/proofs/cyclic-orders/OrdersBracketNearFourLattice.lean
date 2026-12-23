import OrdersBracketNearFourDefs
import OrdersShortNearFour
import Mathlib.Data.Int.Interval

/-! The lattice of simultaneous lifts of a character stack. Keeping the
horizontal class in the graph makes taking sums of lifts exact. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {Y : ZMod p → Vec r} {χ : Fin r → ZMod p}

def graph (χ : Fin r → ZMod p) : AddSubgroup (ZMod p × Vec r) where
  carrier := {u | ∀ i, ∃ m : ℤ, (p:ℝ)*u.2 i = m ∧ (m : ZMod p) = χ i * u.1}
  zero_mem' := by intro i; exact ⟨0,by simp,by simp⟩
  add_mem' := by
    intro u v hu hv i
    obtain ⟨s,hs,hs'⟩ := hu i
    obtain ⟨t,ht,ht'⟩ := hv i
    exact ⟨s+t,by simp [mul_add,hs,ht],by simp [hs',ht',mul_add]⟩
  neg_mem' := by
    intro u hu i
    obtain ⟨s,hs,hs'⟩ := hu i
    exact ⟨-s,by simp [hs],by simp [hs']⟩

def lattice (χ : Fin r → ZMod p) : Submodule ℤ (Vec r) :=
  (graph χ).toIntSubmodule.map (LinearMap.snd ℤ (ZMod p) (Vec r))

lemma mem_lattice {x : Vec r} : x ∈ lattice χ ↔ ∃ h, (h,x) ∈ graph χ := by
  constructor
  · rintro ⟨⟨h,y⟩,hy,he⟩
    change y = x at he
    subst y
    exact ⟨h,hy⟩
  rintro ⟨h,hh⟩
  exact ⟨(h,x),hh,rfl⟩

lemma full (χ : Fin r → ZMod p) : Submodule.span ℝ (lattice χ : Set (Vec r)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin r)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  rw [Pi.basisFun_apply]
  refine mem_lattice.mpr ⟨0,?_⟩
  intro i
  by_cases h : i = j
  · exact ⟨p,by simp [h],by simp⟩
  exact ⟨0,by simp [h],by simp⟩

variable [NeZero p]

theorem finite_ball (χ : Fin r → ZMod p) (R : ℝ) :
    {x : Vec r | x ∈ lattice χ ∧ ‖x‖ ≤ R}.Finite := by
  let B := ⌈(p:ℝ)*R⌉
  let T := ↥(Finset.Icc (-B) B)
  let f : (Fin r → T) → Vec r := fun t i => ((t i).val:ℝ) / p
  apply (Set.finite_range f).subset
  rintro x ⟨hx,hr⟩
  obtain ⟨y,hy⟩ := mem_lattice.mp hx
  have hu (i : Fin r) : ∃ m : ℤ, (p:ℝ) * x i = m := by
    obtain ⟨m,hm,_⟩ := hy i
    exact ⟨m,hm⟩
  choose m hm using hu
  have hb (i : Fin r) : |m i| ≤ B := by
    have h : |(m i:ℝ)| ≤ (B:ℝ) := by
      rw [← hm,abs_mul,Nat.abs_cast,← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hr)
        (Nat.cast_nonneg _)).trans (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨fun i => ⟨m i,mem_Icc.mpr (abs_le.mp (hb i))⟩,funext fun i => ?_⟩
  change (m i:ℝ) / p = x i
  rw [← hm,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne p)]

theorem graph_lifts (hY : Lifts n Y) : ∃ χ, ∀ x, (x, Y x) ∈ graph χ := by
  choose χ hc using hY.character
  refine ⟨χ,fun x i => ?_⟩
  obtain ⟨z,hz⟩ := hc i x
  refine ⟨↑(χ i*x).val + (p:ℤ)*z,?_,?_⟩
  · change (p:ℝ) * Y x i = _
    rw [hz,mul_add,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    rfl
  · simp

theorem realize {h : ZMod p} {v : Vec r} (hy : (h,Y h) ∈ graph χ)
    (hv : (h,v) ∈ graph χ) : Realizes Y h v := by
  intro i
  obtain ⟨m,hm,hc⟩ := (graph χ).sub_mem hy hv i
  change (p:ℝ)*(Y h i - v i) = m at hm
  change (m : ZMod p) = χ i * (h-h) at hc
  rw [sub_self,mul_zero] at hc
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  refine ⟨t,mul_left_cancel₀ (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0) ?_⟩
  rw [hm,ht,Int.cast_mul,Int.cast_natCast]

theorem basis (χ : Fin r → ZMod p) :
    ∃ (β : Fin r → Vec r) (h : Fin r → ZMod p) (dual : Vec r →ₗ[ℝ] Vec r),
      (∀ i, (h i,β i) ∈ graph χ) ∧ (∀ x ∈ lattice χ, ∀ i, ∃ m:ℤ, dual x i = m) ∧
      (∀ x, x = ∑ i, dual x i • β i) ∧ (∀ i, 0 < ‖β i‖) ∧
      ∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^(3*r) * ‖x‖ := by
  obtain ⟨β,dual,hβ,hd,he,hp,hb,_⟩ := reduced_full (lattice χ) (finite_ball χ) (full χ)
    (show Module.finrank ℝ (Vec r) = r by rw [Module.finrank_pi,Fintype.card_fin])
  choose h hh using fun i => mem_lattice.mp (hβ i)
  exact ⟨β,h,dual,hh,hd,he,hp,hb⟩

#print axioms finite_ball
#print axioms graph_lifts
#print axioms realize
#print axioms basis
end ShortGrid
end Cyclic.Orders.NearFour
end
