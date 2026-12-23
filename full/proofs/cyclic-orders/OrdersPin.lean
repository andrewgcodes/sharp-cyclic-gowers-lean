import OrdersPinSuccess

/-! Conditional on one fixed anchor and its incident reports,
the two remaining labels have independent base laws. Any unused
report can be absorbed into the arbitrary acceptance weight. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G B C : Type} [Fintype X] [Fintype B] [Fintype C] [AddCommGroup G]

def SectionTest {I : Type} (w : I → ℝ) (H : I → X → ℂ) (p α : ℝ) : Prop :=
  ∃ (Y L : Type) (_ : Fintype Y) (_ : AddCommGroup L) (x : X → L) (y : Y → L)
    (F : I → Y → ℂ) (V : Y → ℂ) (η D δ ε : ℝ),
    Function.Injective y ∧ 0 < D ∧ Fintype.card Y ≤ p ∧ η*p ≤ Fintype.card X ∧
    (links y x).card ≤ D*p ∧ Agrees y x F H (fun i => 0 < w i) ε ∧
    (∀ i, 0 < w i → ∀ b, ‖F i b‖ = 1) ∧ Gowers.Bdd V ∧ 0 ≤ δ ∧ 0 ≤ ε ∧
    (∀ i, 0 < w i → p*δ ≤ ‖∑ b, V b * F i b‖) ∧ 2*D*α + ε ≤ η*δ^2

theorem SectionTest.success {p α : ℝ} (μ : Law B) {w : B → ℝ} {H : B → X → ℂ}
    (h : SectionTest w H p α) (hp : 0 < p) (hx : Fintype.card X ≤ p) (ha : 0 ≤ α)
    (hH : ∀ i, 0 < w i → ∀ t, ‖H i t‖ = 1) :
    Success μ w (fun i j => overlap p α (H i) (H j)) α := by
  obtain ⟨Y,L,_,_,x,y,F,V,η,D,δ,ε,hy,hD,hY,hX,hd,he,hF,hV,hl,hε,hg,hg'⟩ := h
  exact success_of_test μ w hy hp hD hY hx hX hd he hH hF V hV hl hε ha hg hg'

def marginal (μ : Law B) (ν : Law C) (x : X → G) (p : ℝ)
    (w : B → C → ℝ) (F : B → C → X → ℂ) (i : B) (j : C) :=
  μ.avg fun k => ν.avg fun l => w k l * score x p 1 (ratio (F i j) (F k l))

lemma posterior_eq (μ : Law B) (ν : Law C) (x : X → G) (p : ℝ)
    (w : B → C → ℝ) (F : B → C → X → ℂ) :
    posterior μ ν x p w F =
      μ.avg fun i => ν.avg fun j => w i j * marginal μ ν x p w F i j := by
  simp only [posterior,marginal,← Law.avg_smul,mul_assoc]

theorem posterior_transfer (μ : Law B) (ν : Law C) {x : X → G} {p D ε α : ℝ}
    (hx : Function.Injective x) (hp : 0 < p) (hD : 0 < D) (hc : Fintype.card X ≤ p)
    (hd : (letters x).card ≤ D*p) (hε : 0 ≤ ε) (ha : 0 ≤ α)
    (w : B → C → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, w i j ≤ 1)
    (F : B → C → X → ℂ)
    (hf : ∀ i j, 0 < w i j → ∀ a, ‖F i j a‖ = 1)
    (hm : ∀ k j l, 0 < w k j → 0 < w k l → Matched x (ratio (F k j) (F k l)) ε)
    (hb : ∀ j, SectionTest (fun i => w i j) (fun i => F i j) p α)
    (hc' : ∀ k, SectionTest (w k) (F k) p α) :
    α^7 * (μ.avg fun i => ν.avg (w i))^4 / D - ε ≤
      μ.avg fun i => ν.avg fun j => w i j * marginal μ ν x p w F i j := by
  rw [← posterior_eq]
  exact posterior_bound μ ν hx hp hD hc hd hε ha w hw hv F hf hm
    (fun j => (hb j).success μ hp hc ha (fun i => hf i j))
    (fun k => (hc' k).success ν hp hc ha (hf k))

#print axioms chain
#print axioms SectionTest.success
#print axioms posterior_transfer
end Cyclic.Orders.Joint.Pin
end
