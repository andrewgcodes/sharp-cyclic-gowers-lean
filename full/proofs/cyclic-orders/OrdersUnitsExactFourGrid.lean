import OrdersUnitsExactFourKernel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Restricting a coordinate family to a basis of the dual preserves
detection. A grid point is determined by these coordinates on its
image and a second coordinate list for the short kernel differences. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.KernelGrid
open Finset Module
open Coord (integral)
open scoped Classical
set_option autoImplicit false
variable {r h N : ℕ}

theorem coordinates (W : Submodule ℝ (Vec r)) :
    ∃ d ≤ finrank ℝ W, ∃ a : Fin d → Fin r,
      ∀ x ∈ W, (∀ i, x (a i) = 0) → x = 0 := by
  let f := fun i : Fin r => (LinearMap.proj i : Vec r →ₗ[ℝ] ℝ).domRestrict W
  obtain ⟨ι,b,_,he,hi⟩ := exists_linearIndependent' ℝ f
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have hc := hi.fintype_card_le_finrank
  rw [finrank_linearMap,finrank_self,mul_one] at hc
  refine ⟨Fintype.card ι,hc,b ∘ e,?_⟩
  intro x hx h
  funext j
  have hh : f j ∈ Submodule.span ℝ (Set.range (f ∘ b)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hh
  change f j ⟨x,hx⟩ = 0
  rw [← hc,LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨k,rfl⟩ := e.surjective i
  change c (e k) * x (b (e k)) = 0
  exact mul_eq_zero_of_right _ (h k)

def point (z : Fin r → Fin N) : Vec r := fun i => (z i).val

lemma point_integral (z : Fin r → Fin N) : integral (point z) := by
  intro i
  exact ⟨(z i).val,by simp [point]⟩

lemma point_norm (z : Fin r → Fin N) : ‖point z‖ ≤ (N:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  simp [point]

lemma point_sub (z w : Fin r → Fin N) : ‖point z - point w‖ ≤ (N:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
  have hz : (point z i) ≤ N := Nat.cast_le.mpr (z i).isLt.le
  have hw : (point w i) ≤ N := Nat.cast_le.mpr (w i).isLt.le
  constructor <;> linarith [show 0 ≤ point z i by unfold point;positivity,
    show 0 ≤ point w i by unfold point;positivity]

lemma point_injective : Function.Injective (point (r:=r) (N:=N)) := by
  intro z w e
  funext i
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (congrFun e i))

theorem packing (B : Vec r →ₗ[ℝ] Vec h) (hint : ∀ x, integral x → integral (B x))
    (V : Submodule ℝ (Vec r)) (n a : ℕ) (hb : ∀ x, ‖B x‖ ≤ (2:ℝ)^a * ‖x‖)
    (hv : ∀ x ∈ lattice B, ‖x‖ ≤ (2:ℝ)^n → x ∈ V) :
    n*r ≤ (n+a+2)*finrank ℝ B.range + n*finrank ℝ V := by
  obtain ⟨d,hd,u,hu⟩ := coordinates B.range
  obtain ⟨l,hl,v,he⟩ := coordinates V
  let N := 2^n
  let M := 2^(n+a)
  let J := Icc (-(M:ℤ)) (M:ℤ)
  let X := Fin r → Fin N
  have hb' (z : X) : ‖B (point z)‖ ≤ (M:ℝ) := by
    refine (hb _).trans ((mul_le_mul_of_nonneg_left (point_norm z) (by positivity)).trans_eq ?_)
    unfold M N
    push_cast
    rw [pow_add,mul_comm]
  choose c hc hc' using fun (z : X) (i : Fin d) =>
    int_bound (hint _ (point_integral z) (u i)) ((Coord.abs_coord_le _ _).trans (hb' z))
  let encode : X → (Fin d → ↥J) × (Fin l → Fin N) :=
    fun z => (fun i => ⟨c z i,hc z i⟩,fun i => z (v i))
  have hinj : Function.Injective encode := by
    intro z w ez
    have hzero : B (point z - point w) = 0 := by
      rw [map_sub]
      apply hu _ (B.range.sub_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
      intro i
      have h : c z i = c w i := congrArg Subtype.val (congrFun (congrArg Prod.fst ez) i)
      rw [Pi.sub_apply,hc',hc',h,sub_self]
    have hi : point z - point w ∈ lattice B :=
      ⟨(point_integral z).sub (point_integral w),hzero⟩
    have hv' := hv _ hi (by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using point_sub z w)
    apply point_injective
    apply sub_eq_zero.mp
    apply he _ hv'
    intro i
    have h : z (v i) = w (v i) := congrFun (congrArg Prod.snd ez) i
    rw [Pi.sub_apply,point,point,h,sub_self]
  have hcJ : Fintype.card ↥J ≤ 2^(n+a+2) := by
    rw [Fintype.card_coe,show J = Icc _ _ from rfl,Int.card_Icc,pow_add _ (n+a)]
    have hM : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
    change _ ≤ M * 4
    omega
  have hh := Fintype.card_le_of_injective encode hinj
  simp only [X,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hh
  refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
  rw [pow_mul,pow_add,pow_mul,pow_mul]
  exact hh.trans (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hcJ d).trans (Nat.pow_le_pow_right (by positivity) hd))
    (Nat.pow_le_pow_right (by unfold N;positivity) hl))

#print axioms coordinates
#print axioms packing
end Cyclic.Orders.NearFour.Exact.KernelGrid
end
