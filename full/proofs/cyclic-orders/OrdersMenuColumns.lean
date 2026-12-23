import OrdersMenuResidue
import OrdersDilation

/-! The seed columns use the original frequencies. Their number
is the row count times the length of the digit list, independently
of the size of the dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour.Exact (center center_circle)
variable {p r n m l : ℕ} {I J : Type}

def times (x : I → ℝ) (y : J → ℝ) (z : I × J) := x z.1 * y z.2

lemma Integral.times {x : I → ℝ} {y : J → ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (Menu.times x y) := by
  rintro ⟨i,j⟩
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy j
  exact ⟨a*b,by simp only [Menu.times,ha,hb,Int.cast_mul]⟩

lemma int_vector {x : I → ℝ} (hx : Integral x) (hb : Bounded n x) :
    ∃ z : I → ℤ, (∀ i, (z i).natAbs ≤ 2^n) ∧ ∀ i, (z i:ℝ) = x i := by
  choose z hz using hx
  refine ⟨z,fun i => ?_,fun i => (hz i).symm⟩
  have h := hb i
  rw [hz,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  exact_mod_cast h

lemma layout {X V : Type} [Fintype X] [AddCommGroup V] (f : X → V)
    (a : X → ℤ) (ha : ∀ i, (a i).natAbs ≤ 2^n) :
    IBox n (f ∘ (Fintype.equivFin X).symm) (∑ i, a i • f i) := by
  let e := (Fintype.equivFin X).symm
  refine ⟨a ∘ e,fun i => ha (e i),?_⟩
  exact (e.sum_comp (fun i => a i • f i)).symm

def table [DecidableEq I] (θ : Fin r → I → ℝ) (J : Type) :=
  fun j : (I ⊕ Fin r) × J => fun z : I × J =>
    (Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) θ j.1) z.1 *
    (Pi.single j.2 1 : J → ℝ) z.2

def columns [Fintype I] [DecidableEq I] (θ : Fin r → I → ℝ) (J : Type) [Fintype J] :=
  (table θ J) ∘ (Fintype.equivFin _).symm

theorem outer_box [Fintype I] [DecidableEq I] [Fintype J] {θ : Fin r → I → ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : IBox n (Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) θ ∘
      (Fintype.equivFin (I ⊕ Fin r)).symm) x)
    (hy : Integral y) (hb : Bounded m y) :
    IBox (n+m) (columns θ J) (times x y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,he⟩ := int_vector hy hb
  let e := Fintype.equivFin (I ⊕ Fin r)
  let c := fun j : (I ⊕ Fin r) × J => a (e j.1) * b j.2
  have hc (j) : (c j).natAbs ≤ 2^(n+m) := by
    unfold c
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (ha _) (hb _)
  have H := layout (table θ J) c hc
  suffices h : (∑ i, c i • table θ J i) =
      times (ev (Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) θ ∘ e.symm) a) y by
    rw [h] at H
    exact H
  funext z
  unfold times ev
  rw [Finset.sum_apply,Finset.sum_apply,Fintype.sum_prod_type,
      ← e.sum_comp (fun j => (a j • (Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) θ ∘ e.symm) j : I → ℝ) z.1)]
  simp only [table,c,Pi.single_apply,Pi.smul_apply,Function.comp_apply,
    Equiv.symm_apply_apply,zsmul_eq_mul,Int.cast_mul,he,mul_ite,mul_zero,mul_one,
    sum_ite_eq,mem_univ,if_true,sum_mul]
  exact sum_congr rfl fun i _ => by ring

#print axioms outer_box
end Cyclic.Orders.Joint.Menu
end
