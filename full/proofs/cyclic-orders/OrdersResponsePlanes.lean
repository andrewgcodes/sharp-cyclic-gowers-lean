import OrdersResponseRotate

noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem planes (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V},
      eps (A*t^b) ≤ pr D → Separate3 D F →
      ∃ E, (∀ z, E z → D z) ∧ eps (C*t^b) ≤ pr E ∧ Separate3 E F ∧
        (∃ j ≤ C, Plane (j*t^b) (j*t^(b+1)) E F) ∧
        (∃ j ≤ C, Plane (j*t^b) (j*t^(b+1)) (forward E) (forward F)) ∧
        (∃ j ≤ C, Plane (j*t^b) (j*t^(b+1)) (forward (forward E)) (forward (forward F))) := by
  obtain ⟨U,_,hu⟩ := Plane.thin (V:=V) b hb A ha
  obtain ⟨J,_,hj⟩ := Plane.thin (V:=V) b hb (A+1+U) (by omega)
  obtain ⟨L,_,hl⟩ := Plane.thin (V:=V) b hb (A+1+U+1+J) (by omega)
  let C := A+1+U+1+J+1+L
  refine ⟨C,by unfold C; omega,fun t ht => ?_⟩
  obtain ⟨M₀,h₀⟩ := hu t ht
  obtain ⟨M₁,h₁⟩ := hj t ht
  obtain ⟨M₂,h₂⟩ := hl t ht
  refine ⟨max M₀ (max M₁ M₂),?_⟩
  intro p _ hp D F hD hF
  obtain ⟨P,hP,hp',H₀⟩ := h₀ (by omega) hD hF
  have f₀ := hF.restrict hP
  obtain ⟨Q,hQ,hq',H₁⟩ := h₁ (by omega) (hp'.trans_eq (pr_forward P).symm) f₀.forwarded
  have f₁ := f₀.forwarded.restrict hQ
  obtain ⟨R,hR,hr',H₂⟩ := h₂ (by omega) (hq'.trans_eq (pr_forward Q).symm) f₁.forwarded
  let E := forward R
  have h₃ (z) (hz : E z) : P z :=
    hQ ((rot _).symm ((rot _).symm z)) (hR ((rot _).symm z) hz)
  have h₄ (z) (hz : forward E z) : Q z :=
    hR ((rot _).symm ((rot _).symm z)) hz
  refine ⟨E,fun z hz => hP z (h₃ z hz),hr'.trans_eq (pr_forward R).symm,f₀.restrict h₃,
    ⟨U,by unfold C; omega,H₀.restrict h₃⟩,⟨J,by unfold C;omega,H₁.restrict h₄⟩,
    ⟨L,by unfold C;omega,H₂⟩⟩

#print axioms planes
end Cyclic.Orders.Joint.Response
end
