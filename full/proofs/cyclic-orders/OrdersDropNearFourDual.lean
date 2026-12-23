import OrdersDropNearFourDualChart
import OrdersDropNearFourDualModes

/-! Polynomial Euclidean transference for a possibly non-full lattice.
The mode selected by the twisted tent gives an integral functional on
the period subgroup. Extend the small correction by orthogonality. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}
variable [FiniteDimensional ℝ E]

lemma polynomial {D : ℕ} (hd : d ≤ D) (hR : 0 < R) :
    (d:ℝ) * (4*((d:ℝ)+1)/gap R d) ≤ ((D:ℝ)+2)^13/R := by
  let a := (D:ℝ)+2
  have ha : 2 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) D]
  have h : (d:ℝ)+1 ≤ a := by unfold a; linarith [Nat.cast_le (α:=ℝ) |>.mpr hd]
  have h' : (d:ℝ) ≤ a := by linarith
  have hs : (steps d:ℝ) ≤ 16*a^2 := by
    unfold steps
    push_cast
    have h₁ : 8*((d:ℝ)+1)+3 ≤ 11*a := by linarith
    have h₂ := mul_le_mul h₁ h' (Nat.cast_nonneg (α:=ℝ) d) (by linarith)
    nlinarith
  have hst : 0 < (steps d:ℝ) := by unfold steps; positivity
  calc
    _ = 32 * d * ((d:ℝ)+1) * (steps d:ℝ) / R := by unfold gap; field_simp; ring
    _ ≤ 32*a*a*(16*a^2)/R := by gcongr
    _ = 2^9 * a^4/R := by ring
    _ ≤ a^9 * a^4/R := by gcongr
    _ = _ := by rw [←pow_add]

omit [FiniteDimensional ℝ E] in
lemma correct (V : Submodule ℝ E) (e : OrthonormalBasis (Fin d) ℝ V)
    (X Y : V →ₗ[ℝ] ℝ) (b : ℝ) (h : ∀ i, |Y (e i) - X (e i)| ≤ b) :
    ∃ u : E, ‖u‖ ≤ d*b ∧ ∀ z : V, inner ℝ u z.val = Y z - X z := by
  let f := Y-X
  let u := ∑ i, f (e i) • (e i).val
  refine ⟨u,(norm_sum_le _ _).trans ?_,fun z => ?_⟩
  · calc
      _ ≤ ∑ _ : Fin d, b := sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,show ‖(e i).val‖ = 1 from e.norm_eq_one i,mul_one]
        exact h i
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · have he := congrArg f (e.sum_repr z)
    rw [map_sum] at he
    change inner ℝ u z.val = f z
    refine Eq.trans ?_ he
    rw [show u = _ from rfl,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,map_smul,smul_eq_mul,e.repr_apply_apply,mul_comm]
    rfl

lemma transference_bound (Λ : AddSubgroup E) (hR : 0 < R)
    (h : ∀ z ∈ Λ, ‖z‖ ≤ R → z = 0) (x : E) :
    ∃ y : E, (∀ z ∈ Λ, ∃ a : ℤ, inner ℝ y z = a) ∧
      ‖x-y‖ ≤ ((finrank ℝ E:ℝ)+2)^13/R := by
  let V := plane Λ
  let e := stdOrthonormalBasis ℝ V
  let X := (innerₗ E x).comp V.subtype
  obtain ⟨A,ha⟩ := chart Λ hR h
  obtain ⟨m,hm⟩ := choose_mode A X e
  obtain ⟨u,hu,he⟩ := correct V e X (A.mode m) _ hm
  refine ⟨x+u,fun z hz => ?_,?_⟩
  · let v : V := ⟨z,Submodule.subset_span hz⟩
    obtain ⟨a,hz'⟩ := ha v hz m
    refine ⟨a,?_⟩
    rw [inner_add_left]
    have hv : inner ℝ u z = A.mode m v - inner ℝ x z := he v
    rw [hv,hz',add_sub_cancel]
  · rw [sub_add_cancel_left,norm_neg]
    exact hu.trans (polynomial V.finrank_le hR)

end Cyclic.Orders.NearFour.Metric.Dual

namespace Cyclic.Orders.NearFour.Metric

theorem transference : Transference :=
  ⟨13,by decide,fun Λ R hR h x => Dual.transference_bound Λ hR h x⟩

#print axioms transference
end Cyclic.Orders.NearFour.Metric
end
