import OrdersPlaneCrossed

/-! Subtract the equations at common neighbours and cancel both
intercepts in a pair of differences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Plane
open Finset
open Cube (pr)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H E G : Type} [Fintype H] [Nonempty H] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {r n m v a b c d : ℕ} {f : H → H → G}
    {x u : H → Coeff r} {D : H × H × H → Prop}

variable {P : H × H → Prop} {ref : Coeff r → H} {A B : H → Coeff r →+ G}
  {U V : H → Coeff r → G}

def represents (π : E →+ G) (n : ℕ) (x u : H → Coeff r) (P : H × H → Prop)
    (f : H → H → G) (A B : H → Coeff r →+ G) (U V : H → Coeff r → G) :=
  ∀ s t, P (s,t) →
    Close π (2^n) (f s t - (A s (x t)+U s (u t))) ∧
    Close π (2^n) (f s t - (B t (x s)+V t (u s)))

def diff (u : H → Coeff r) (ref : Coeff r → H) (x : H → Coeff r) (s : H) :=
  x s-x (ref (u s))

def slant (u : H → Coeff r) (ref : Coeff r → H) (A : H → Coeff r →+ G) (s : H) :=
  A s-A (ref (u s))

omit [Fintype H] [Nonempty H] in
lemma cancel_line (h : represents π n x u P f A B U V) (hr : ∀ s, u (ref (u s)) = u s)
    {s t : H} (hs : Both P u ref s t) :
    Close π (2^(n+2)) (B t (diff u ref x s) -
      (slant u ref A s (x t)+(U s (u t)-U (ref (u s)) (u t)))) := by
  obtain ⟨h₁,h₂⟩ := h s t hs.1
  obtain ⟨h₃,h₄⟩ := h _ _ hs.2
  have hh := Rectify.sub (Rectify.sub h₁ h₂) (Rectify.sub h₃ h₄)
  rw [hr] at hh
  rw [diff,slant,AddMonoidHom.sub_apply,map_sub]
  convert hh using 1
  · rw [pow_add];ring
  abel

omit [Fintype H] [Nonempty H] in
theorem rectangle (h : represents π n x u P f A B U V) (hr : ∀ s, u (ref (u s)) = u s)
    {s t t' : H} (hs : Both P u ref s t) (ht : Both P u ref s t') (he : u t = u t') :
    Close π (2^(n+3)) ((B t-B t') (diff u ref x s) - slant u ref A s (x t-x t')) := by
  have hh := Rectify.sub (cancel_line h hr hs) (cancel_line h hr ht)
  rw [he] at hh
  rw [AddMonoidHom.sub_apply,map_sub]
  convert hh using 1
  · rw [show n+3 = n+2+1 by omega,pow_succ,mul_two]
  abel

#print axioms rectangle
end Cyclic.Orders.Joint.Plane
end
