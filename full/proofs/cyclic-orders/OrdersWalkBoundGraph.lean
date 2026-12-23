import OrdersWalkBoundRadius

/-! A total map with a short defect list supplies a
small code directly. No thinning of the entire input is needed to
set up the random walk. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx)
open Denom.Exact (IBox ev enum total_box)
open NearFour.Exact.Spectral (boxBalls)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    {B : Balls V} {f : H → V}

def Palette (n : ℕ) (B : Balls V) (f : H → V) :=
  ∃ P : Idx n → V, ∀ a b, ∃ i, B.near n (f a + f b - f (a+b) - P i)

omit [Fintype H] in
theorem difference_code (h : Palette n B f) :
    ∃ φ : H × H → H × Idx n, ((B.scaled (n+n)).graph H).precise (fun x => (x,f x)) φ 1 := by
  obtain ⟨P,hP⟩ := h
  choose i hi using hP
  refine ⟨fun v => (v.1 - v.2,i (v.1 - v.2) v.2),?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [Prod.mk.injEq] at he
  refine ⟨sub_eq_zero.mpr he.1,?_⟩
  have h₁ := hi (a-b) b
  have h₂ := hi (c-d) d
  rw [sub_add_cancel,he.2,he.1] at h₁
  rw [sub_add_cancel] at h₂
  change B.near ((n+n)*1) (f a - f b - (f c - f d))
  rw [mul_one]
  convert B.minus h₂ h₁ using 1
  abel

omit [Fintype H] in
lemma from_chain {F : Ordered.Row 1 H V} (h : Coefficients.chain B 1 n F) :
    Palette n B (fun x => F (Fin.cons x Fin.elim0)) := by
  obtain ⟨_,P,_,hp⟩ := h
  refine ⟨fun i => P i Fin.elim0,?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hp x y
  exact ⟨i,hi⟩

#print axioms difference_code
#print axioms from_chain
end Cyclic.Orders.Joint.Walks
end
