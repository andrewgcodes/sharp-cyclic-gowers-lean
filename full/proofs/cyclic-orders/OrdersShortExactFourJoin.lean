import OrdersShortExactFourBlock

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

namespace Block
variable (a : Block Λ P ι) (b : Block (image Λ P) Q κ)

/-- Lift a quotient vector with each earlier coordinate centered.
No integrality of a short-block coordinate on arbitrary points is assumed. -/
lemma centered {y : E} (hy : y ∈ image Λ P) :
    ∃ w ∈ Λ, P w = y ∧ ∀ i, |a.c i w| ≤ 1 := by
  obtain ⟨x,hx,rfl⟩ := in_image.mp hy
  let z := fun j => round (a.c j x)
  let w := x - ∑ j, z j • a.b j
  refine ⟨w,Λ.sub_mem hx (Λ.sum_mem fun j _ => Λ.smul_mem _ (a.mem j)),?_,?_⟩
  · simp [w,a.kill]
  intro i
  have he : a.c i w = a.c i x - (z i:ℝ) := by
    simp [w,map_sum,a.dual,zsmul_eq_mul]
  rw [he]
  exact (abs_sub_round _).trans (by norm_num)

structure Lift (a : Block Λ P ι) (b : Block (image Λ P) Q κ) where
  w : κ → E
  mem : ∀ j, w j ∈ Λ
  proj : ∀ j, P (w j) = b.b j
  small : ∀ i j, |a.c i (w j)| ≤ 1

lemma lift_exists : Nonempty (Lift a b) := by
  choose w h h' hw using fun j => a.centered (b.mem j)
  exact ⟨w,h,h',fun i j => hw j i⟩

namespace Lift
variable {a b} (l : Lift a b)

def res : E →ₗ[ℝ] E := LinearMap.id - ∑ j, ((b.c j).comp P).smulRight (l.w j)

lemma res_eq (x : E) : l.res x = x - ∑ j, b.c j (P x) • l.w j := by
  simp [res,LinearMap.sum_apply]

lemma proj_res (x : E) (hx : x ∈ Λ) : P (l.res x) = Q (P x) := by
  have hp := b.recov (P x) (in_image.mpr ⟨x,hx,rfl⟩)
  rw [l.res_eq,map_sub,map_sum]
  simp only [map_smul,l.proj]
  rw [← hp,sub_sub_cancel]

lemma int_tail (x : E) (hx : x ∈ Λ) (hz : (Q.comp P) x = 0) (j : κ) :
    ∃ z : ℤ, b.c j (P x) = (z:ℝ) := b.integer j _ (in_image.mpr ⟨x,hx,rfl⟩) hz

lemma res_mem (x : E) (hx : x ∈ Λ) (hz : (Q.comp P) x = 0) : l.res x ∈ Λ := by
  rw [l.res_eq]
  refine Λ.sub_mem hx (Λ.sum_mem fun j _ => ?_)
  obtain ⟨z,hz⟩ := int_tail (b := b) x hx hz j
  rw [hz,Int.cast_smul_eq_zsmul]
  exact Λ.smul_mem _ (l.mem j)

def join : Block Λ (Q.comp P) (ι ⊕ κ) where
  b := Sum.elim a.b l.w
  c := Sum.elim (fun i => (a.c i).comp l.res) (fun j => (b.c j).comp P)
  mem := by rintro (i | j);exact a.mem i; exact l.mem j
  kill := by rintro (i | j) <;> simp [a.kill,l.proj,b.kill]
  dual := by
    rintro (i|i) (j|j) <;> simp [a.kill,l.proj,l.res_eq,b.dual,a.dual,ite_smul]
  integer := by
    rintro (i|j) x hx hz
    · exact a.integer i _ (l.res_mem x hx hz) ((l.proj_res x hx).trans hz)
    exact int_tail (b := b) x hx hz j
  recov := by
    intro x hx
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply]
    have hs : l.res x - P (l.res x) = ∑ i, a.c i (l.res x) • a.b i := by
      have ha : ∀ v ∈ hull Λ, v - P v = ∑ i, a.c i v • a.b i := by
        intro v hv
        unfold hull at hv
        induction hv using Submodule.span_induction with
        | mem v hv => exact a.recov v hv
        | zero => simp
        | add u v _ _ hu hv =>
          simp only [map_add,add_smul,sum_add_distrib,← hu,← hv];abel
        | smul c v _ hv =>
          simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,← hv,smul_sub]
      apply ha
      rw [l.res_eq]
      exact (hull Λ).sub_mem (Submodule.subset_span hx)
        ((hull Λ).sum_mem fun j _ => (hull Λ).smul_mem _ (Submodule.subset_span (l.mem j)))
    rw [← hs,l.proj_res x hx,l.res_eq]
    abel

end Lift
end Block
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
