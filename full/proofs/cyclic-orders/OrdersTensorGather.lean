import OrdersTensorProjected

/-! The precision is linear in the bit budget and
the logarithm of the mixed width. The number of appended
columns is quadratic in the pair width and linear in its
product with the ordinary cost. -/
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


def probes (n r : ℕ) := 2*r+4*n+10

def bitsFor (n u : ℕ) := 2*n+u+6

lemma enough_probes (n r u : ℕ) :
    Reclose.labelCost r r (n+2) (n^2) + n + 6 ≤ bitsFor n u * probes n r := by
  unfold Reclose.labelCost bitsFor probes
  nlinarith [Nat.zero_le (n*r),Nat.zero_le (u*r),Nat.zero_le (u*n),Nat.zero_le (n^2)]

set_option maxHeartbeats 2700000 in
theorem Sheet.Prepared.gather {u : ℕ} (h : S.Prepared D F n r q a)
    (hf : Separate3 D F) (hd : eps n ≤ pr D) (hw : S.width ≤ 2^u)
    (hp : 2^(bitsFor n u+3) ≤ p) (hl : 2^((n+r+2)^5) < p) :
    ∃ γ : Fin S.d → ZMod p, S.Characters γ ∧
      ∃ (U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)) (m : ℕ), m ≤ 3*r*probes n r ∧
      ∃ ω : Fin m → Vec (S.q+S.width),
        S.Selected γ U ω (n+2) (bitsFor n u) (probes n r) ∧
        ∃ E, (∀ x, E x → D x) ∧ eps (8*(n+1)+7) ≤ pr E ∧ S.Projected γ U (n+2) E := by
  obtain ⟨γ,hγ⟩ := h.bounded.characters
  obtain ⟨U,m,hm,ω,hS⟩ := h.bounded.select (N:=n+r+2) (t:=n+2)
    (b:=probes n r) γ (by omega) (by omega) (by omega) (by unfold probes;omega) hp hl
  obtain ⟨E,hE,he,hc⟩ := h.controlled hf hγ hS hd
    (S.radius_works hw le_rfl) (enough_probes n r u)
  obtain ⟨T,hT,ht,hp'⟩ := hc.project (h.restrict hE) he
  exact ⟨γ,hγ,U,m,hm,ω,hS,T,fun x hx => hE x (hT x hx),ht,hp'⟩

#print axioms enough_probes
#print axioms Sheet.Prepared.gather

end Cyclic.Orders.Joint.Response
end
