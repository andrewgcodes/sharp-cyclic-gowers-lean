import OrdersDescentReverseBase
import OrdersCoordVariableDefs
import OrdersPromoteUpperDefs
import OrdersMomentsWeights

/-! On a frozen pattern, the signed variable part of one moment
is exactly the alternating sum on an upper face. Only the common
part contributes to the integral box. -/
noncomputable section
namespace Cyclic.Orders.Agreement.UpperBox
open Finset Moments Denom.Exact Coefficients
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {k j L n d t : ℕ}

lemma inside_upper {A : H → Prop} {c : Params k H} (h : inside A c)
    (u : Word k) (hu : u.card = j) : inside A (upperProj u hu c) := by
  intro w
  have hd : Disjoint u (w.map (Upper.free u hu)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hw
    obtain ⟨v,_,rfl⟩ := mem_map.mp hw
    exact Upper.free_notMem u hu v hi
  rw [slot_upperProj]
  simpa only [slot_eq,upper,sum_union hd,add_assoc] using h (u ∪ w.map (Upper.free u hu))

lemma signed_box (B : Balls V) (u : Word k) {P : Fin d → V} {x y : V}
    (hx : IBox L P x) (h : B.near t (x + sign u • y)) :
    Thick B t (IBox L P) y := by
  rcases neg_one_pow_eq_or ℤ u.card with hs|hs
  · refine ⟨-x, neg hx, ?_⟩
    rw [sign,hs,one_smul,add_comm] at h
    rwa [sub_neg_eq_add]
  · refine ⟨x,hx,?_⟩
    rw [sign,hs,neg_one_smul,← sub_eq_add_neg] at h
    simpa only [neg_sub] using B.inv h

def frozen (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (T : H → H → ℝ)
    (c : Params k H) (w : Word k) : H → ℝ :=
  ev P (z w) + sign w • T (slot w c)

lemma frozen_apply (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (T : H → H → ℝ)
    (c : Params k H) (w : Word k) (x : H) :
    frozen P z T c w x =
      (∑ i, (z w i:ℝ)*P i x) + (-1:ℝ)^w.card * T (slot w c) x := by
  simp only [frozen,Pi.add_apply,ev,Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,sign,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma frozen_np {P : Fin d → H → ℝ} {T : H → H → ℝ} (hP : ∀ i, NP j L (P i))
    (hT : Choice j L T) (z : Word k → Fin d → ℤ) (c : Params k H) (w : Word k) :
    NP j (d*L+L) (frozen P z T c w) := by
  obtain ⟨S,_,hS,hT⟩ := hT
  rw [show frozen P z T c w = _ from funext (frozen_apply P z T c w)]
  simpa only [Fintype.card_fin] using
    (NP.combination hP (fun i => (z w i:ℝ))).add ((hS _ (hT (slot w c))).scale ((-1:ℝ)^w.card))

lemma frozen_prob [Fintype H] (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ)
    (T : H → H → ℝ) (c : Params k H) :
    Cube.pr (fun y => Variable.eval (frozen P z T c) y = 0) =
      Cube.pr (ReverseEq P z (fun w => T (slot w c))) := by
  simp only [Variable.eval,frozen_apply]
  rfl

lemma frozen_row (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (T : H → H → ℝ)
    (c : Params k H) (u : Word k) (hu : u.card = j) :
    Variable.row (frozen P z T c) u = (∑ w : Word k with u ⊆ w, ev P (z w)) +
      sign u • alt (fun w => T (slot w (upperProj u hu c))) := by
  rw [← face_upperProj,← moment_face,Variable.row,← sum_filter]
  simp only [frozen,sum_add_distrib,Moments.moment]

lemma projected {P : Fin d → H → ℝ} {T : H → H → ℝ} {z : Word k → Fin d → ℤ}
    {A : H → Prop} {c : Params k H} (u : Word k) (hu : u.card = j)
    (B : Balls (H → ℝ)) (hz : ∀ w i, |z w i| ≤ (2:ℤ)^L)
    (ha : inside A c) (h : B.near t (Variable.row (frozen P z T c) u)) :
    event A T (Thick B t (IBox (L+k) P)) (upperProj u hu c) := by
  rw [frozen_row P z T c u hu] at h
  exact ⟨inside_upper ha u hu, signed_box B u (collect P hz _) h⟩

#print axioms projected
end Cyclic.Orders.Agreement.UpperBox
end
