import OrdersCoordExactFourGrid

/-! A simultaneous primal and dual frame. The omitted dual rows are
integral on the original lattice and uniformly bounded. Their common
kernel retains every sufficiently small lattice shift. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Finset Module
open scoped Classical
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
  {h : ℕ} {D W : ℝ}

structure System (Λ : Submodule ℤ E) (h : ℕ) (D : ℝ) where
  b : Fin h → E
  dual : E →ₗ[ℝ] Vec h
  mem : ∀ i, b i ∈ Λ
  integer : ∀ x ∈ Λ, Coord.integral (dual x)
  expand : ∀ x ∈ Λ, x = ∑ i, dual x i • b i
  pos : ∀ i, 0 < ‖b i‖
  bound : ∀ i x, |dual x i| * ‖b i‖ ≤ D * ‖x‖
  unit : ∀ i j, dual (b j) i = if i = j then 1 else 0

theorem systems (hs : Seysen) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (Λ : Submodule ℤ E), (∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite) →
        ∀ {r : ℕ}, finrank ℝ (Submodule.span ℝ (Λ : Set E)) ≤ r → r ≤ A*t^16 →
        ∃ h ≤ r, Nonempty (System Λ h ((2:ℝ)^(C*t^8))) := by
  obtain ⟨C,hC,hf⟩ := hs A hA
  refine ⟨C,hC,?_⟩
  intro t ht E inst inst' fin Γ hΓ r hr hdim
  obtain ⟨b,u,hb,hu,he,hp,hk,hδ⟩ := hf t ht (hr.trans hdim) Γ hΓ rfl
  exact ⟨_,hr,⟨b,u,hb,hu,fun x hx => he x (Submodule.subset_span hx),hp,hk,hδ⟩⟩

namespace System
variable (F : System Λ h D)

def omitLong (W : ℝ) : E →ₗ[ℝ] Vec h :=
  LinearMap.pi fun i => if 2*‖F.b i‖ ≤ W then 0 else (LinearMap.proj i).comp F.dual

lemma omitLong_apply (W : ℝ) (x : E) (i : Fin h) :
    F.omitLong W x i = if 2*‖F.b i‖ ≤ W then 0 else F.dual x i := by
  by_cases hi : 2*‖F.b i‖ ≤ W <;> simp [omitLong,hi]

lemma omitLong_int (W : ℝ) {x : E} (hx : x ∈ Λ) : Coord.integral (F.omitLong W x) := by
  intro i
  rw [omitLong_apply]
  split
  · exact ⟨0,by simp⟩
  exact F.integer x hx i

lemma omitLong_bound (hD : 0 ≤ D) (hW : 0 < W) (x : E) :
    ‖F.omitLong W x‖ ≤ (2*D/W)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [omitLong_apply]
  split
  · rw [norm_zero]; positivity
  rename_i h
  rw [Real.norm_eq_abs,div_mul_eq_mul_div,le_div_iff₀ hW]
  calc
    _ ≤ |F.dual x i| *(2*‖F.b i‖) := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)
    _ = 2*(|F.dual x i| *‖F.b i‖) := by ring
    _ ≤ 2*(D*‖x‖) := mul_le_mul_of_nonneg_left (F.bound i x) (by norm_num)
    _ = _ := by ring

lemma short_mem {i : Fin h} (hi : 2*‖F.b i‖ ≤ W) : F.omitLong W (F.b i) = 0 := by
  ext j
  rw [omitLong_apply,F.unit]
  by_cases hj : j=i <;> simp [hj,hi]

lemma vanished {x : E} (hx : F.omitLong W x = 0) (i : Fin h) (hi : ¬2*‖F.b i‖ ≤ W) :
    F.dual x i = 0 := by
  simpa only [omitLong_apply,if_neg hi,Pi.zero_apply] using congrFun hx i

lemma kill_small (hD : 0 ≤ D) (hW : 0 < W) {x : E} (hx : x ∈ Λ)
    (hb : 2*D/W*‖x‖ < 1) : F.omitLong W x = 0 :=
  Coord.integral_small (F.omitLong_int W hx) ((F.omitLong_bound hD hW x).trans_lt hb)

end System

#print axioms systems
#print axioms System.kill_small
end Cyclic.Orders.NearFour.Exact.Grid
