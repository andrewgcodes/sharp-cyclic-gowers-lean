import OrdersCrossingOffer
import OrdersArityWitness

/-! The same selected graph is used for both the
comparison and the initial Fourier estimate. The threshold
on the prime may absorb the entire sampling requirement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


def OffersAt (d A C n p : ℕ) [Fact (Nat.Prime p)] : Prop :=
  ∀ {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p},
    Gowers.Glue.unit F → eps n ≤ Gowers.U (d+3) (fun x => (F x:ℂ)) →
    Selected d (Spectrum.cost d*n) F E ξ → Offers d A C n E ξ

def Supply (d b : ℕ) : Prop :=
  ∃ A C n₀ : ℕ, ∀ t : ℕ, 2 ≤ t → n₀ ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → OffersAt d A C (t^b) p

theorem OffersAt.readout {A C : ℕ} (h : OffersAt d A C n p)
    (hn : 1 ≤ n) (hp : 2^(A*n+3) < p) (hq : 2^(publicRate d A*n^2) ≤ p)
    (hf : Gowers.Glue.unit F) (hu : eps n ≤ Gowers.U (d+3) (fun x => (F x:ℂ))) :
    Readout d (publicRate d A+C) n F := by
  obtain ⟨E,ξ,hs,hw⟩ := sweep_from_norm d hn hf hu
  exact hw.of_offer hn hp hq (h hf hu hs)

theorem Supply.scaled {b : ℕ} (h : Supply d b) : Scaled d b := by
  obtain ⟨A,C,n₀,h⟩ := h
  have hr : 1 ≤ publicRate d A := rate_pos _ _ _
  refine ⟨publicRate d A+C,n₀,by omega,?_⟩
  intro t ht h₀
  obtain ⟨P,hp⟩ := h t ht h₀
  refine ⟨max P (max (2^(A*t^b+3)+1) (2^(publicRate d A*(t^b)^2))),?_⟩
  intro p _ hsize F hf hu
  obtain ⟨hP,hQ⟩ := max_le_iff.mp hsize
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hQ
  exact OffersAt.readout (d:=d) (A:=A) (C:=C) (n:=t^b) (p:=p)
    (hp hP) (Nat.one_le_pow _ _ (by omega)) h₁ h₂ hf hu

#print axioms OffersAt.readout
#print axioms Supply.scaled

end Cyclic.Orders.Joint.Crossing
end
