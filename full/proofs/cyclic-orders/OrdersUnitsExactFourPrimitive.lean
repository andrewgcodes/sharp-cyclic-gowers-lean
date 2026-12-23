import OrdersUnitsExactFourKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extend an integer functional on the integer kernel. The image of
the grid is a finite-type torsion-free module, hence its presentation
splits over the integers. A final rounding of a real row combination
controls the norm without changing any kernel value. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.KernelGrid
open Module Finset
open Coord (integral)
open scoped Classical
set_option autoImplicit false
variable {r h : ℕ}

def cast (r : ℕ) : (Fin r → ℤ) →ₗ[ℤ] Vec r where
  toFun x i := x i
  map_add' x y := by funext i; simp
  map_smul' a x := by funext i; simp [zsmul_eq_mul]

lemma cast_integral (z : Fin r → ℤ) : integral (cast r z) := fun i => ⟨z i,rfl⟩

lemma cast_surj {x : Vec r} (hx : integral x) : ∃ z, cast r z = x := by
  choose z hz using hx
  exact ⟨z,funext fun i => (hz i).symm⟩

lemma scalar_extension (f : (Fin r → ℤ) →ₗ[ℤ] ℝ) :
    ∃ g : Vec r →ₗ[ℝ] ℝ, ∀ z, g (cast r z) = f z := by
  let v := fun i : Fin r => (Pi.single i (1:ℤ) : Fin r → ℤ)
  refine ⟨Fintype.linearCombination ℝ (fun i => f (v i)),fun z => ?_⟩
  have he : ∑ i, z i • v i = z := by
    funext j
    simp [v,Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← he,map_sum]
  rw [Fintype.linearCombination_apply]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ];rfl

variable (B : Vec r →ₗ[ℝ] Vec h) (hB : ∀ x, integral x → integral (B x))
include hB

lemma primitive (v : Vec r →ₗ[ℝ] ℝ) (hv : ∀ x ∈ lattice B, ∃ a : ℤ, v x = a) :
    ∃ g : Vec r →ₗ[ℝ] ℝ, (∀ x, integral x → ∃ a : ℤ, g x = a) ∧
      ∀ x, B x = 0 → g x = v x := by
  let F := (B.restrictScalars ℤ).comp (cast r)
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let P := (LinearMap.id : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) - s.comp F.rangeRestrict
  have hk (z) : cast r (P z) ∈ lattice B := by
    refine ⟨cast_integral _,?_⟩
    change F (z-s (F.rangeRestrict z)) = 0
    have hh : F (s (F.rangeRestrict z)) = F z :=
      congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict z))
    rw [map_sub,hh,sub_self]
  obtain ⟨g,hg⟩ := scalar_extension ((v.restrictScalars ℤ).comp ((cast r).comp P))
  change ∀ z, g (cast r z) = v (cast r (P z)) at hg
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := cast_surj hx
    rw [hg]
    exact hv _ (hk z)
  have hh : B.ker ≤ (g-v).ker := by
    rw [← span_eq B hB]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z,rfl⟩ := cast_surj hx.1
    have hz : F.rangeRestrict z = 0 := Subtype.ext hx.2
    have hp : P z = z := by simp [P,hz]
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,hg,hp,sub_self]
  intro x hx
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh (LinearMap.mem_ker.mpr hx)))

omit hB in
lemma row_span (f : Vec r →ₗ[ℝ] ℝ) (hf : ∀ x, B x = 0 → f x = 0) :
    ∃ c : Vec h, ∀ x, f x = ∑ i, c i * B x i := by
  let l := fun i : Fin h => (LinearMap.proj i : Vec h →ₗ[ℝ] ℝ).comp B
  have hker : ⨅ i, (l i).ker ≤ f.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact hf x (funext fun i => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨c,fun x => ?_⟩
  rw [← hc,LinearMap.sum_apply]
  rfl

theorem short_extension {M : ℝ} (hb : ∀ x, ‖B x‖ ≤ M*‖x‖)
    (v : Vec r →ₗ[ℝ] ℝ) (hv : ∀ x ∈ lattice B, ∃ a : ℤ, v x = a)
    (hsmall : ∀ x, |v x| ≤ ‖x‖) :
    ∃ b : Vec r →ₗ[ℝ] ℝ, (∀ x, integral x → ∃ a : ℤ, b x = a) ∧
      (∀ x, |b x| ≤ (1+h*M)*‖x‖) ∧ ∀ x, B x = 0 → b x = v x := by
  obtain ⟨g,hg,he⟩ := primitive B hB v hv
  obtain ⟨c,hc⟩ := row_span B (g-v) (by intro x hx; rw [LinearMap.sub_apply,he x hx,sub_self])
  let b := g - ∑ i : Fin h, (⌊c i⌋:ℝ) • (LinearMap.proj i : Vec h →ₗ[ℝ] ℝ).comp B
  have be (x) : b x = g x - ∑ i, (⌊c i⌋:ℝ) * B x i := by
    rw [show b = _ - _ from rfl,LinearMap.sub_apply,LinearMap.sum_apply]
    rfl
  refine ⟨b,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := hg x hx
    choose m hm using hB x hx
    refine ⟨n-∑ i, ⌊c i⌋*m i,?_⟩
    simp only [be,hn,hm,Int.cast_sub,Int.cast_sum,Int.cast_mul]
  · intro x
    have h₀ : g x - v x = _ := hc x
    have h₁ : b x = v x + ∑ i, Int.fract (c i) * B x i := by
      simp only [be,Int.fract,sub_mul,sum_sub_distrib,← h₀]
      ring
    rw [h₁,add_mul,one_mul,mul_assoc]
    apply (abs_add_le _ _).trans
    refine add_le_add (hsmall x) ((abs_sum_le_sum_abs _ _).trans ?_)
    refine (sum_le_sum (g := fun _ => M*‖x‖) ?_).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    intro i _
    rw [abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans
      ((Coord.abs_coord_le _ _).trans (hb x))
  intro x hx
  simp [be,he x hx,hx]

#print axioms primitive
#print axioms short_extension
end Cyclic.Orders.NearFour.Exact.KernelGrid
end
