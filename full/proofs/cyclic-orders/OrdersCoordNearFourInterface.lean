import OrdersCoordNearFourDefs

/-! Interface for simultaneous geometric matching. The input clock
list, its length, and the output clock are arbitrary. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
set_option autoImplicit false

def Matches {r s m : ℕ} (G : Gate r s) (N : ℕ) (hm : (N+3)*(r+s) ≤ m) (L : ℝ) : Prop :=
  ∀ {p : ℕ} [NeZero p] {S : Type} (v v' : Vec r) (t t' : ZMod p)
    (z z' : S → ZMod p) (δ : ℝ), 0 ≤ δ → δ ≤ L⁻¹ →
    G.gap v t v' t' ≤ δ → (∀ i, G.gap v (z i) v' (z' i) ≤ δ) →
    let A := G.candidate N hm v
    let A' := G.candidate N hm v'
    Selector.Matching ((2:ℝ)^N) (L*δ) A.y A'.y
      (fun i l => phi (A.α i) (z l)) (fun i l => phi (A'.α i) (z' l))
      (fun i => phi (A.α i) t) (fun i => phi (A'.α i) t')

def MatchingTheorem : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {r s m : ℕ} (G : Gate r s) (N : ℕ),
    2 ≤ N → r+s+2 ≤ 2^N → ∀ hm : (N+3)*(r+s) ≤ m, G.Matches N hm ((2:ℝ)^(C*N))

end Cyclic.Orders.NearFour.Gate
