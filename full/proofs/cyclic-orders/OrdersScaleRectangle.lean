import OrdersScalePattern

/-! On the common neighbours of a quadruple, evaluate the
alternating sum of row slopes on a same-class difference.
The four coarse intercepts cancel individually. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
variable {E : Type} [NormedAddCommGroup E] {π : E →+ G}
  {H : Type} [AddCommGroup H]
  {f : H → H → G} {P : H × H → Prop} {x u : H → Coeff r}
  {F : H → Coeff r →+ G} {U : H → Coeff r → G}

def Row (π : E →+ G) (m : ℕ) (P : H × H → Prop) (f : H → H → G)
    (x u : H → Coeff r) (F : H → Coeff r →+ G) (U : H → Coeff r → G) :=
  ∀ s t, P (s,t) → Close π (2^m) (f s t - (F s (x t) + U s (u t)))

def Internal (π : E →+ G) (m : ℕ) (P : H × H → Prop) (f : H → H → G) :=
  ∀ q t, points P q t → Close π (2^m) (alt4 (fun s => f s t) q)

lemma one_quad (h : Row π m P f x u F U) (hf : Internal π m P f)
    {q t} (ht : points P q t) :
    Close π (2^(m+3)) (alt4 F q (x t)+alt4 (fun s => U s (u t)) q) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  have h₀ := Rectify.sub (hf q t ⟨h₁,h₂,h₃,h₄⟩)
    (Rectify.sub ((h _ t h₁).add (h _ t h₂)) ((h _ t h₃).add (h _ t h₄)))
  apply Close.mono _ (show (2:ℝ)^m + (2^m + 2^m + (2^m+2^m)) ≤ 2^(m+3) by
    rw [pow_add];linarith only [show (0:ℝ) < 2^m by positivity])
  simp only [alt4,AddMonoidHom.sub_apply,AddMonoidHom.add_apply] at h₀ ⊢
  convert h₀ using 1
  abel

theorem rectangle (h : Row π m P f x u F U) (hf : Internal π m P f)
    {q t t'} (ht : points P q t) (ht' : points P q t') (he : u t = u t') :
    Close π (2^(m+4)) (alt4 F q (x t) - alt4 F q (x t')) := by
  have hh := Rectify.sub (one_quad h hf ht) (one_quad h hf ht')
  rw [he,add_sub_add_right_eq_sub] at hh
  rwa [show m+4=m+3+1 by omega,pow_succ,mul_two]

#print axioms rectangle
end Cyclic.Orders.Joint.Scale
end
