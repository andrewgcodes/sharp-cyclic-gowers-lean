import OrdersPinPaths

/-! A two-edge path compares a pair of independent accepted labels.
This gives the posterior estimate with a fourth power of the accepted
mass. The arbitrary acceptance weight is applied after the product
law is specified. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G B C : Type} [Fintype X] [Fintype B] [Fintype C] [AddCommGroup G]

def ratio (F H : X → ℂ) := fun a => F a * conj (H a)

def overlap (p κ : ℝ) (F H : X → ℂ) : ℝ :=
  if p*κ ≤ ‖∑ a, ratio F H a‖ then 1 else 0

lemma overlap_range (p κ : ℝ) (F H : X → ℂ) :
    0 ≤ overlap p κ F H ∧ overlap p κ F H ≤ 1 := by
  unfold overlap; split <;> simp

omit [Fintype X] in
lemma ratio_bdd {F H : X → ℂ} (hf : Gowers.Bdd F) (hh : Gowers.Bdd H) :
    Gowers.Bdd (ratio F H) := by
  intro a
  rw [ratio,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hh _)

theorem two_edge {x : X → G} {p D ε κ : ℝ} (hx : Function.Injective x)
    (hp : 0 < p) (hD : 0 < D) (hc : Fintype.card X ≤ p)
    (hd : (letters x).card ≤ D*p) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    {F U H : X → ℂ} (hf : Gowers.Bdd F) (hu : ∀ t, ‖U t‖ = 1) (hh : Gowers.Bdd H)
    (hm : Matched x (ratio U H) ε) :
    κ^4 / D * (overlap p κ F U * overlap p κ U H) ≤
      score x p 1 (ratio F H) + ε := by
  unfold overlap
  split
  next h₁ =>
    split
    next h₂ =>
      have hU : Gowers.Bdd U := fun a => (hu a).le
      have h := chain hx hp hD hc hd hε hκ (ratio F U) (fun _ : Fin 1 => ratio U H)
        (ratio_bdd hf hU) (fun _ => ratio_bdd hU hh) (fun _ => hm) h₁ (fun _ => h₂)
      have he (t) : ratio F U t * ratio U H t = ratio F H t := by
        simp only [ratio]
        rw [show F t * conj (U t) * (U t * conj (H t)) =
          F t * conj (H t) * (U t * conj (U t)) by ring,
          Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
        simp
      rw [one_mul,mul_one]
      simpa only [prod_const,card_univ,Fintype.card_fin,pow_one,he,Nat.cast_one,one_mul]
        using sub_le_iff_le_add.mp h
    simp only [mul_zero]
    exact add_nonneg (score_nonneg _ hp _ _) hε
  simp only [zero_mul,mul_zero]
  exact add_nonneg (score_nonneg _ hp _ _) hε

def posterior (μ : Law B) (ν : Law C) (x : X → G) (p : ℝ)
    (w : B → C → ℝ) (F : B → C → X → ℂ) :=
  μ.avg fun i => ν.avg fun j => μ.avg fun k => ν.avg fun l =>
    w i j * w k l * score x p 1 (ratio (F i j) (F k l))

theorem posterior_bound (μ : Law B) (ν : Law C) {x : X → G} {p D ε α : ℝ}
    (hx : Function.Injective x) (hp : 0 < p) (hD : 0 < D) (hc : Fintype.card X ≤ p)
    (hd : (letters x).card ≤ D*p) (hε : 0 ≤ ε) (ha : 0 ≤ α)
    (w : B → C → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, w i j ≤ 1)
    (F : B → C → X → ℂ)
    (hf : ∀ i j, 0 < w i j → ∀ a, ‖F i j a‖ = 1)
    (hm : ∀ k j l, 0 < w k j → 0 < w k l → Matched x (ratio (F k j) (F k l)) ε)
    (hb : ∀ j, Success μ (fun i => w i j)
      (fun i k => overlap p α (F i j) (F k j)) α)
    (hc' : ∀ k, Success ν (w k)
      (fun j l => overlap p α (F k j) (F k l)) α) :
    α^7 * (μ.avg fun i => ν.avg (w i))^4 / D - ε ≤ posterior μ ν x p w F := by
  let R := fun j i k => overlap p α (F i j) (F k j)
  let T := fun k j l => overlap p α (F k j) (F k l)
  let δ := α^4/D
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have h := path_bound μ ν ha w hw hv R T (fun _ _ _ => (overlap_range ..).1)
    (fun _ _ _ => overlap_range ..) hb hc'
  apply sub_le_iff_le_add.mpr
  rw [show α^7 * (μ.avg fun i => ν.avg (w i))^4 / D =
    δ * (α^3 * (μ.avg fun i => ν.avg (w i))^4) by unfold δ; ring]
  apply (mul_le_mul_of_nonneg_left h hδ).trans
  rw [posterior,μ.avg_swap ν,paths,← Law.avg_smul,← ν.avg_const ε,← Law.avg_add]
  refine ν.avg_mono fun j _ => ?_
  rw [← Law.avg_smul,← μ.avg_const ε,← Law.avg_add]
  refine μ.avg_mono fun i _ => ?_
  rw [← Law.avg_smul,← Law.avg_smul,← μ.avg_const ε,← Law.avg_add]
  refine μ.avg_mono fun k _ => ?_
  rw [chance,← Law.avg_smul,← Law.avg_mul,← Law.avg_smul,← Law.avg_smul,
    ← ν.avg_const ε,← Law.avg_add]
  refine ν.avg_mono fun l _ => ?_
  have nn := score_nonneg x hp 1 (ratio (F i j) (F k l))
  have hnon := add_nonneg (mul_nonneg (mul_nonneg (hw i j) (hw k l)) nn) hε
  rcases (hw i j).eq_or_lt with hi|hi
  · simpa only [← hi,zero_mul,mul_zero] using hnon
  rcases (hw k j).eq_or_lt with hj|hj
  · rw [← hj,zero_mul,zero_mul,mul_zero,mul_zero];exact hnon
  rcases (hw k l).eq_or_lt with hl|hl
  · simpa only [← hl,zero_mul,mul_zero] using hnon
  have hstep : δ * (R j i k * T k j l) ≤ score x p 1 (ratio (F i j) (F k l)) + ε :=
    two_edge hx hp hD hc hd hε ha (fun a => (hf _ _ hi a).le) (hf _ _ hj)
      (fun a => (hf _ _ hl a).le) (hm k j l hj hl)
  calc
    _ = w i j * w k l * (δ * (R j i k * T k j l)) * w k j := by ring
    _ ≤ w i j * w k l * (δ * (R j i k * T k j l)) :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg hi.le hl.le)
        (mul_nonneg hδ (mul_nonneg (overlap_range ..).1 (overlap_range ..).1))) (hv k j)
    _ ≤ w i j * w k l * (score x p 1 (ratio (F i j) (F k l)) + ε) :=
      mul_le_mul_of_nonneg_left hstep (mul_nonneg hi.le hl.le)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left hε (mul_le_one₀ (hv i j) hl.le (hv k l)))

#print axioms two_edge
#print axioms posterior_bound
end Cyclic.Orders.Joint.Pin
end
