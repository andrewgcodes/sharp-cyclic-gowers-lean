import OrdersTensorSelect

/-! Reclose the actual sheet with an explicit
bound on the corrected lift. There is no loss in the scalar
identity, and no increase of the coarse alphabet. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Tube Retraction Wide killed enlarged insertTop)
variable {S} [Fact (Nat.Prime p)] {N b m B t : ℕ}
    {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
    {ω : Fin m → Vec (S.q+S.width)}


variable (S) in
def Sheet.Reclosed {m : ℕ} (ω : Fin m → Vec (S.q+S.width))
    (P : ∀ i, Submodule ℝ (Vec (S.newWidth i))) (J : ∀ i, Retraction (P i))
    (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → ℝ) (H : ℝ) :=
  ∀ x, D x → ∃ e : Vec (S.q+S.width+m), ‖e‖ ≤ H ∧
    enlarged S.fullMap ω e + S.table x = S.target F x ∧
    integral (e - insertTop m (Reclose.model S.mixedTop (S.bare x) (S.repaired P J x)))

set_option maxHeartbeats 1800000 in
theorem reclose_sheet (k A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u : ℕ, 2 ≤ u →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {S : Sheet p} {D : Point (ZMod p) → Prop}
      {F : Point (ZMod p) → ℝ} {n r q a m t B b : ℕ} {γ : Fin S.d → ZMod p}
      {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)} {ω : Fin m → Vec (S.q+S.width)},
      S.Prepared D F n r q a → S.Characters γ → S.Selected γ U ω t B b →
      S.q+S.width+m ≤ A*u^k →
      ∀ J : ∀ i, Retraction (S.kernelAt γ U t i),
        S.Reclosed ω (S.kernelAt γ U t) J D F
          (S.radius n + ((S.q+S.width+m:ℕ):ℝ)*2^(C*u^2+(B+4))) := by
  obtain ⟨C,hC,h⟩ := Reclose.correction k A hA
  refine ⟨C,hC,?_⟩
  intro u hu p _ S D F n r q a m t B b γ U ω hP hγ hT hd J
  obtain ⟨G,hG⟩ := hP.realized
  intro x hx
  let y := Reclose.model S.mixedTop (S.bare x) (S.repaired (S.kernelAt γ U t) J x)
  have hi (l) (hl : Tube (enlarged S.fullMap ω) (eps (B+4)) l) :
      ∃ z : ℤ, l (insertTop m (G x)) - l (insertTop m y) = z := by
    have h₁ := (Reclose.smaller_tube S.fullMap ω (eps_pos _).le hl).1
    exact hG.pass (S.kernelAt γ U t) J hP.bounded hγ h₁ (hT.kill l hl) hx
  obtain ⟨e,he,hb,hz⟩ := h u hu hd (B+4) (enlarged S.fullMap ω)
    (insertTop m (G x)) (insertTop m y) hi
  refine ⟨e,hb.trans (add_le_add ((Reclose.bound_original _).trans (hG _ hx).1) le_rfl),?_,hz⟩
  rw [he,Reclose.enlarge_original]
  exact (hG x hx).2.1

#print axioms reclose_sheet

end Cyclic.Orders.Joint.Response
end
