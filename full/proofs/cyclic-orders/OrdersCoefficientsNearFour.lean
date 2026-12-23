import OrdersCoefficientsNearFourFinish
import OrdersCoefficientsNearFourSeparated
import OrdersMomentsNearFourSeparate
import OrdersOrderedNearFour

/-! Mixed metric lifting for cyclic inputs. The error space may map
into a proper subgroup of the target. The same integer and lifts
therefore work for all exact components as well. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

theorem Metric.snap : Metric.Snap := Metric.snap_of_separated Metric.separated

theorem Slope.metric_lift : Slope.MetricLift :=
  Metric.of_snap Metric.snap torsion_lifts

namespace Metric

theorem mixed :
    ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {G V U : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup U] {d : ℕ}, d ≤ 2^(A*n) →
    ∀ (π : Vec d →+ G) (ι : G →+ U) (cover : V →+ U), Function.Surjective cover →
    ∀ (S : ZMod p → Prop) (f : ZMod p → G),
      eps (A*n) ≤ Cube.pr (Good π S f) →
      ∃ (T : ZMod p → Prop) (D l : ℕ) (Z : ZMod p → Vec l) (c : V) (L : Vec l →ₗ[ℝ] V),
        (∀ x, T x → S x) ∧ eps (C*n) ≤ Cube.pr T ∧
        1 ≤ D ∧ D ≤ 2^(C*n) ∧ Lifts (C*n) Z ∧
        ∀ x, T x → Close (ι.comp π) ((2:ℝ)^(C*n)) (D • ι (f x) - cover (c + L (Z x))) := by
  intro A ha
  obtain ⟨b,hb,h⟩ := snap A ha
  obtain ⟨a,_,hT⟩ := torsion_lifts b hb
  refine ⟨a+b,by omega,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G V U _ _ _ _ d hd π ι cover hcover S f hf
  obtain ⟨S',g,hS',he,hg⟩ := hR hp hd π S f hf
  have hQ : eps (b*n) ≤ Cube.pr (Quadruples S' (ι ∘ g)) := by
    refine he.trans (Cube.pr_mono ?_)
    rintro z ⟨h₁,h₂,h₃,h₄,he⟩
    exact ⟨h₁,h₂,h₃,h₄,by simp only [Function.comp_apply,← map_add,he]⟩
  obtain ⟨T,ht,hpr,l,D,Z,L,c,hD,hd',hZ,hg'⟩ := hT n hn cover hcover S' _ hQ
  have hu : a*n ≤ (a+b)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨T,D,l,Z,c,L,fun x hx => hS' _ (ht x hx),(eps_le hu).trans hpr,hD,
    hd'.trans (Nat.pow_le_pow_right (by decide) hu),enlarge hZ hu,?_⟩
  intro x hx
  obtain ⟨z,hz,hπ⟩ := (hg x (ht _ hx)).nsmul D
  refine ⟨z,hz.trans ?_,?_⟩
  · rw [add_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd') (by positivity)
  · rw [AddMonoidHom.comp_apply,hπ,map_nsmul,map_sub,nsmul_sub,← hg' x hx]
    rfl

#print axioms separated
#print axioms snap
#print axioms mixed
#print axioms Slope.metric_lift
end Metric
end Cyclic.Orders.NearFour
end
