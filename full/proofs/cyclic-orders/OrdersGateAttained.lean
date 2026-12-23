import OrdersGateFit
import OrdersGenerator

/-! Collect the discrepancies actually attained by the short
alphabet. Sums of these discrepancies have a common bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}
open NearFour.Exact (sums sums_iff)
variable {T : Finset G} {R N : ℕ}

def attained (A : I → Z m) (F : I → G) (q : ℕ) : Set G :=
  {x | ∃ w, Tests A q w ∧ eval F w = x}

lemma zero_attained : (0:G) ∈ attained A F q := by
  exact ⟨0,by simp [Tests,cost,eval],by simp [eval]⟩

lemma add_attained {x : G} {M : ℕ} (h : x ∈ sums M (attained A F q))
    (hh : M ≤ 2^n) : x ∈ attained A F (n+q) := by
  obtain ⟨g,hg,hx⟩ := (sums_iff x).mp h
  choose w hw he using hg
  refine ⟨∑ j, w j,⟨?_,?_⟩,?_⟩
  · rw [pow_add]
    apply (Capacity.cost_sum w (fun j => (hw j).1)).trans
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hh
  · rw [Capacity.eval_sum]
    exact sum_eq_zero fun j _ => (hw j).2
  rw [Capacity.eval_sum]
  exact (sum_congr rfl fun j _ => he j).trans hx

def Covered (A : I → Z m) (F : I → G) (q J : ℕ) : Prop :=
  ∃ T : Finset G, T.card ≤ 2^J ∧ ∀ w, Tests A q w → eval F w ∈ T

theorem Covered.control (h : Covered A F (5*N+q) (N*R)) :
    ∃ T : Finset G, sums ((2^N)^5) (attained A F q) ⊆ T ∧ T.card ≤ (2^N)^R := by
  obtain ⟨T,ht,he⟩ := h
  refine ⟨T,?_,by rw [← pow_mul];exact ht⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := add_attained hx (n:=5*N) (by rw [mul_comm 5,pow_mul])
  exact he w hw

#print axioms Covered.control
end Cyclic.Orders.Joint.Gate
end
