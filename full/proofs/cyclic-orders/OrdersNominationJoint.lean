import OrdersNominationDifferences

/-! Pick responses once per measurement and numerical label.
The domain is thinned only after imposing all three label events
and capacity for the same seed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Covers budget)
open Denom.Exact (IBox)
open Response (Included)

variable {V X B : Type} [AddCommGroup V] [Fintype X] [Nonempty X]
  {p n a b m j k d r l g : ℕ} [Fact (Nat.Prime p)]

def Offer (D : X → Prop) (q : X → B) (P : X → Fin k → Fin d → V)
    (j : ℕ) (u : B) (e : Fin k → V) (v : V) :=
  ∀ x, D x → q x = u → ∀ i, IBox j (P x i) (v-e i)

set_option maxHeartbeats 800000 in
theorem jointly (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 2^(n*(budget a b*m)) < p)
    (ha : 4 ≤ n*(a*m)) (D : X → Prop) (hD : eps g ≤ pr D) (q : Fin 3 → X → B)
    (P : Draw p n a b m → X → Fin k → Fin d → V)
    (R : Draw p n a b m → ℕ) (U : ∀ σ, Fin (R σ) → V)
    (hc : ∀ x, D x → 4/5 ≤ pr (fun σ => Included (P σ x) (U σ) r l))
    (A : Fin 3 → Finset (Fin k → V)) (hA : ∀ i, (A i).card ≤ 2^(n*(a*m)-4))
    (E : Fin 3 → B → (Fin k → V) → Prop) (he : ∀ i u v, E i u v → v ∈ A i)
    (h : ∀ i u e, E i u e → e ≠ 0 → ∃ T : ZMod p → Prop, eps (n*(b*m)) ≤ pr T ∧
      ∀ σ : Draw p n a b m, Covers T (2^n) σ → ∃ v, Offer D (q i) (P σ) j u e v) :
    ∃ (σ : Draw p n a b m) (F : X → Prop) (C : Fin 3 → B → (Fin k → V) → V),
      (∀ i u, C i u 0 = 0) ∧ (∀ x, F x → D x) ∧ eps (g+1) ≤ pr F ∧
      (∀ x, F x → Included (P σ x) (U σ) r l) ∧
      ∀ x, F x → ∀ i e, E i (q i x) e →
        ∀ z, D z → q i z = q i x → ∀ t, IBox j (P σ z t) (C i (q i x) e - e t) := by
  let G := fun i u σ e v => Offer D (q i) (P σ) j u e v
  have H (i u) := nominate hn hm hp (A i) (hA i) ha (E i u) (he i u) (G i u)
    (fun _ _ _ _ _ t => by rw [Pi.zero_apply,sub_zero];exact IBox.zero _ _) (h i u)
  choose C h₀ h₁ using H
  let Q := fun i u σ => ∀ e, E i u e → G i u σ e (C i u σ e)
  obtain ⟨σ,F,hF,hf,hg,hq⟩ := freeze D hD _ hc Q q h₁
  exact ⟨σ,F,fun i u => C i u σ,fun i u => h₀ i u σ,hF,hf,hg,
    fun x hx i => hq x hx i⟩

#print axioms jointly
end Cyclic.Orders.Joint.Menu
end
