import OrdersUnitsExactFourDefs
import OrdersCoordIdealLinear
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Integral kernel points span the real kernel of an integer matrix.
The proof clears one common denominator for each rational vector and
also records the discreteness needed to invoke lattice reduction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.KernelGrid
open Module Finset Sharp.Vertical
open Coord (integral)
open scoped Classical
set_option autoImplicit false
variable {r h : ℕ} (B : Vec r →ₗ[ℝ] Vec h)

def lattice : Submodule ℤ (Vec r) where
  carrier := {x | integral x ∧ B x = 0}
  zero_mem' := ⟨Coord.integral_zero,map_zero B⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_,by rw [map_add,ha.2,hb.2,add_zero]⟩
    obtain ⟨m,hm⟩ := ha.1 i
    obtain ⟨n,hn⟩ := hb.1 i
    exact ⟨m+n,by rw [Pi.add_apply,hm,hn,Int.cast_add]⟩
  smul_mem' := by
    intro m a ha
    refine ⟨fun i => ?_,by rw [map_zsmul,ha.2,smul_zero]⟩
    obtain ⟨n,hn⟩ := ha.1 i
    exact ⟨m*n,by rw [Pi.smul_apply,hn,zsmul_eq_mul,Int.cast_mul]⟩

lemma mem (x : Vec r) : x ∈ lattice B ↔ integral x ∧ B x = 0 := Iff.rfl

lemma int_bound {R : ℕ} {x : ℝ} (hx : ∃ z : ℤ, x = z) (hR : |x| ≤ (R:ℝ)) :
    ∃ z ∈ Icc (-(R:ℤ)) (R:ℤ), x = (z:ℝ) := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z,mem_Icc.mpr (by exact_mod_cast abs_le.mp hR),rfl⟩

lemma finite_ball (R : ℝ) : {x : Vec r | x ∈ lattice B ∧ ‖x‖ ≤ R}.Finite := by
  let N := ⌈R⌉₊
  let I := ↥(Icc (-(N:ℤ)) (N:ℤ))
  let f := fun v : Fin r → I => (fun i => ((v i).val : ℝ))
  refine (Set.finite_range f).subset ?_
  intro x hx
  have hh (i : Fin r) := int_bound (hx.1.1 i) ((Coord.abs_coord_le x i).trans
    (hx.2.trans (Nat.le_ceil R)))
  choose z hz he using hh
  exact ⟨fun i => ⟨z i,hz i⟩,funext fun i => (he i).symm⟩

lemma rational (hint : ∀ x, integral x → integral (B x)) :
    ∃ f : Sharp.VecQ r →ₗ[ℚ] Sharp.VecQ h, extendQ f = B := by
  have H (i : Fin r) : integral (B (Coord.axis i 1)) :=
    hint _ (by simpa using Coord.axis_int i 1)
  choose z hz using H
  let f : Sharp.VecQ r →ₗ[ℚ] Sharp.VecQ h :=
    Fintype.linearCombination ℚ (fun i j => (z i j:ℚ))
  refine ⟨f,LinearMap.ext fun x => ?_⟩
  rw [← unit_expansion x,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,← realQ_unit,extendQ_apply,realQ_unit]
  congr 1
  funext j
  simp [f,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,ite_apply,
    Sharp.Vertical.realQ,hz]

lemma clear (x : Sharp.VecQ r) : ∃ n : ℕ, 0 < n ∧ integral ((n:ℝ) • realQ x) := by
  let N := ∏ i, (x i).den
  refine ⟨N,prod_pos (fun i _ => (x i).den_pos),fun i => ?_⟩
  obtain ⟨b,hb⟩ := dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)
  have he : ((x i).den:ℝ) * (x i:ℝ) = (x i).num := by exact_mod_cast (x i).den_mul_eq_num
  refine ⟨(b:ℤ)*(x i).num,?_⟩
  change (N:ℝ) * (x i:ℝ) = _
  rw [show N = (x i).den * b from hb,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← he]
  ring

theorem span_eq (hint : ∀ x, integral x → integral (B x)) :
    Submodule.span ℝ (lattice B : Set (Vec r)) = B.ker := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.2)) ?_
  obtain ⟨f,hf⟩ := rational B hint
  have ht : realSpace f.ker = B.ker := (Nil.realSpace_ker f).trans (congrArg LinearMap.ker hf)
  rw [← ht]
  apply realSpace_le
  intro x hx
  have he : B (realQ x) = 0 := by
    rw [← hf,extendQ_apply,LinearMap.mem_ker.mp hx,realQ_zero]
  obtain ⟨n,hn,hz⟩ := clear x
  have hm : (n:ℝ) • realQ x ∈ lattice B := ⟨hz,by rw [map_smul,he,smul_zero]⟩
  have hh := (Submodule.span ℝ (lattice B : Set (Vec r))).smul_mem (n:ℝ)⁻¹
    (Submodule.subset_span hm)
  rwa [inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0)] at hh

#print axioms finite_ball
#print axioms span_eq
end Cyclic.Orders.NearFour.Exact.KernelGrid
end
