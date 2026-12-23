import OrdersActivationScalar

/-! The constant and clock rows are integral relations on the
presented letters. Reduce only the bounded individual relations
on real or formal letters. Their integral multiples can then be
added in an honest subgroup without any further cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}
variable [Fintype I]

lemma collect (P : Fin d → V) (z : I → Fin d → ℤ) (u : I → ℤ) :
    eval (fun i => ev P (z i)) u = ev P (eval z u) := by
  simpa only [LinearMap.toAddMonoidHom_coe,NearFour.Anchor.read_apply,ev] using
    Menu.eval_map (NearFour.Anchor.read P).toAddMonoidHom z u

lemma scale (P : I → V) (u : I → ℤ) (c : ℕ) :
    eval (fun i => c • P i) u = c • eval P u := by
  simp only [eval,smul_sum,smul_comm _ c]

lemma exact_zero [Module ℝ V] (q : I → V) (P : Fin d → V) (z : I → Fin d → ℤ)
    (u : I → ℤ) (c : ℕ) (hc : 1 ≤ c) (he : ∀ i, c • q i = ev P (z i))
    (hz : eval z u = 0) : eval q u = 0 := by
  have h : c • eval q u = 0 := by
    rw [← scale]
    simp_rw [he]
    rw [collect,hz]
    simp [ev]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.mpr (by omega))

lemma subgroup_zero {R : AddSubgroup G} (P : I → G) (B : Fin d → G)
    (z : I → Fin d → ℤ) (u : I → ℤ) (c : ℕ)
    (he : ∀ i, ev B (z i) - c • P i ∈ R) (hz : eval z u = 0) :
    c • eval P u ∈ R := by
  have h : eval (fun i => ev B (z i) - c • P i) u ∈ R :=
    R.sum_mem fun i _ => R.zsmul_mem (he i) _
  rw [Menu.eval_sub,collect,hz,scale,show ev B 0 = 0 by simp [ev],zero_sub] at h
  simpa only [neg_neg] using R.neg_mem h

namespace ListData
variable {q : X → V} {P : X → G} {R : AddSubgroup G} (A : ListData q n m)

lemma read_slot (h : respects q P R k) (x : Option X) (z : Fin A.d → ℤ) (c : ℕ)
    (hc : 2^n*cost z+c ≤ 2^k) (he : c • fill q x = ev A.U z) :
    ev (A.images P) z - c • fill P x ∈ R := by
  cases x with
  | none =>
    change ev _ _ - c • (0:G) ∈ _
    rw [smul_zero,sub_zero]
    exact A.kernel h z (by omega) (by simpa [fill] using he.symm)
  | some x => exact A.actual h z x c hc he

theorem mixed [Module ℝ V] (h : respects q P R k)
    (x : I → Option X) (z : I → Fin A.d → ℤ) (c : ℕ) (hc : 1 ≤ c)
    (hcost : ∀ i, 2^n*cost (z i)+c ≤ 2^k)
    (he : ∀ i, c • fill q (x i) = ev A.U (z i))
    (u v : I → ℤ) (hu : eval z u = 0) (hv : eval z v = 0) :
    eval (fill q ∘ x) u = 0 ∧ c • eval (fill P ∘ x) v ∈ R :=
  ⟨exact_zero _ A.U z u c hc he hu,subgroup_zero _ (A.images P) z v c
    (fun i => A.read_slot h (x i) _ _ (hcost i) (he i)) hv⟩

#print axioms mixed
end ListData
end Cyclic.Orders.Joint.Activation
end
