import OrdersPartnersNearFourBatch

/-! Extract one large common set with a popular chance of a gentle
update under a fresh independent label. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace Kernel

def Prefix : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℕ, 1 ≤ C ∧
    ∀ n m : ℕ, 2 ≤ n → C*n ≤ m → ∀ {I Ω V : Type} [Fintype I] [Fintype Ω]
      (p : Law I) (μ F : Law Ω) (R : Ω → I → Prop), Batch p μ R m →
      F.dominated id μ → F.KL μ ≤ ((A*m*n:ℕ):ℝ) →
      ∀ S : Finset V, ∀ P : I → V → Prop, ∀ N : ℕ, 0 < N → S.card ≤ 2^(A*n)*N →
      1/2 ≤ F.probability (fun f => N ≤ 2^(A*n)*(S.filter (fun x => ∀ i, R f i → P i x)).card) →
        ∃ D ⊆ S, N ≤ 2^(A*n)*D.card ∧ eps (C*n) ≤ p.probability
          (fun t => (1-ε)*D.card ≤ ((D.filter (P t)).card:ℝ))
#print Prefix
end Kernel
end Cyclic.Orders.NearFour
end
