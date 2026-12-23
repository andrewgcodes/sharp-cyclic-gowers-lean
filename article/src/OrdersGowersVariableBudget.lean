import OrdersGowersVariableRows
import OrdersDenomMetricDefs
import OrdersPartnersVariableDefs

/-! Count the joint moment alphabet and enlarge three bounds at once:
the input model size, the number of generator terms, and the metric
error radius. The enlargement has no effect on the exceptional set. -/
noncomputable section
namespace Cyclic.Orders.Agreement.VariableStep
open Finset Propagate
open Denom.Exact Coefficients
open Sharp (eps)
open Cube (pr values)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {j k L A M d R : ℕ}

def alphabetBits (k L : ℕ) := k + L * 2^k

def budget (k L A M : ℕ) := L + A + M + M*A + M*(2^k*L)

theorem budget_rate (k u v w : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ 1+v*u ≤ C ∧ ∀ L : ℕ, 2 ≤ L →
      (budget k L (L^u) ((alphabetBits k L)^v))^w ≤ L^C := by
  have hA := Rate.self.pow u
  have hM := ((Rate.const k).add (Rate.self.mul (.const (2^k)))).pow v
  have h := ((((Rate.self.add hA).add hM).add (hM.mul hA)).add
    (hM.mul ((Rate.const (2^k)).mul Rate.self))).pow w
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c+v*u+2,by omega,by omega,fun L hL =>
    (hc L hL).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

lemma thick_weaken {P : Fin d → H → ℝ} {x : H → ℝ}
    (h : Thick (npBalls H j A) (M*A) (IBox M P) x)
    (hA : A ≤ R) (hM : M ≤ R) (hD : M*A ≤ R) :
    Thick (npBalls H j R) R (IBox R P) x := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy.mono hM,(npBalls H j R).mono hD (npBalls_weaken he hA)⟩

lemma uses_model [Fintype H] {F : Params k H → Word k → H → ℝ}
    (hf : ∀ c w, NP j L (F c w)) {f : H → ℝ}
    (hu : Uses M (values (Function.uncurry (moment F))) f) :
    NP j (budget k L A M) f := by
  have hs (v) (hv : v ∈ values (Function.uncurry (moment F))) :
      ∃ u c, moment F u c = v := by
    obtain ⟨⟨u,c⟩,rfl⟩ := value_exists hv
    exact ⟨u,c,rfl⟩
  exact (NP.moment_uses hu hs hf).mono (Nat.le_add_left _ _)

def Input (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, eps L ≤ η → ∀ S : Finset (Domain p a b → ℝ),
    S.card ≤ 2^L → (∀ f ∈ S, NP j L f) → ∀ (g : Domain p a b → ℝ)
      (F : Params k (Domain p a b) → Word k → Domain p a b → ℝ),
    (∀ c w, F c w ∈ S) →
    pr (fun c => ¬ alt (fun w => g (slot w c)) = ∑ w, F c w (slot w c)) ≤ η →
    MetricLaws (npBalls _ (j-1) (L^C)) (L^C) (moment F) j (C*η)

#print axioms budget_rate
#print axioms uses_model
end Cyclic.Orders.Agreement.VariableStep
end
