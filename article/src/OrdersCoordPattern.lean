import OrdersCoordPatternLower

/-! A positive-density identity between nil-polynomials on subset
sums lowers all mixed moments. The size of the dictionary before
exact recovery is uniform over the selected tuples. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Propagate
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

namespace Pattern
variable {e m L B : ℕ} {H : Type} [AddCommGroup H]

lemma to_good {f : Word m → H → ℝ} {F D : Finset (H → ℝ)}
    (h : Prepared e L F f) (hle : L ≤ B) (hsub : F ⊆ D)
    (hr : ∀ (τ : Fin (e+1) → Fin m) (t : Fin (e+1) → H) (x : H) (w : Word (e+1)),
      N e B D (points (t,x)) (expression f (slot w (increments τ t,0))))
    (τ : Fin (e+1) → Fin m) (c : Params (e+1) H) :
    Good e (e+1+B+1) D (moment f τ) c := by
  obtain ⟨t,x⟩ := c
  have h₀ : N e (e+1+B) D (points (t,x)) (delta (moment f τ) t 0) := by
    rw [← mixed_difference]
    exact signed_sum (hr τ t x)
  have h₁ := (h.shift τ t x).weaken le_rfl (hle.trans (Nat.le_add_left B (e+1)))
    hsub (Subset.refl _)
  have ht := h₀.sub h₁
  rw [sub_sub_cancel] at ht
  exact ht

theorem moments_good (e m : ℕ) (hp : Propagation e (e+2)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p a : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ {H : Type} [AddCommGroup H] [Fintype H], (∀ x : H, p^a • x = 0) →
      ∀ f : Word m → H → ℝ, (∀ u, NP (e+1) L (f u)) →
      eps L ≤ Cube.pr (fun y => expression f y = 0) →
      ∃ F : Finset (H → ℝ), Dict e (L^C) F ∧
        ∀ (τ : Fin (e+1) → Fin m) (c : Params (e+1) H), Good e (L^C) F (moment f τ) c := by
  obtain ⟨r,hr,hprep⟩ := prepare e m
  obtain ⟨s,hs,hprop⟩ := hp
  obtain ⟨t,ht,hcomp⟩ := compression e
  obtain ⟨C,hC,hsize⟩ := ((Rate.const (e+1)).add
    (((Rate.self.pow r).pow s).pow t)).add (.const 1)
  refine ⟨C,hC,?_⟩
  intro L hL
  have h₀ : L ≤ L^r := le_pow hr
  have h₁ : L^r ≤ (L^r)^s := le_pow hs
  have h₂ : (L^r)^s ≤ ((L^r)^s)^t := le_pow ht
  have h₃ := hsize L hL
  dsimp only at h₃
  obtain ⟨P,hP⟩ := hprop _ (hL.trans h₀)
  refine ⟨P,?_⟩
  intro p a _ hp H inst hfin hkill f hf he
  obtain ⟨F,hF⟩ := hprep hL f hf
  obtain ⟨D,hFD,hD,hd⟩ := hP (a := a) hp hF.dict
  have hk (y : Fin m → H) : p^a • y = 0 := funext fun i => hkill (y i)
  have hm : eps (L^r) ≤ Cube.pr (fun y => N e (L^r) F (∅ ∪ args (tests H m) y)
      (expression f y)) := by
    refine (eps_le h₀).trans (he.trans (Cube.pr_mono ?_))
    intro y hy
    rw [hy]
    exact N.zero
  have hall := hd hk (tests H m) ∅ (tests_size.trans hF.tests) (by simp)
    (expression f) hF.cube hm
  obtain ⟨J,hDJ,hJ,hj⟩ := hcomp _ (hL.trans (h₀.trans h₁)) hD
  have he' : e+1 ≤ 2^((L^r)^s) := hF.depth.trans (h₁.trans (le_two _))
  refine ⟨J,hJ.mono (by omega),fun τ c => ?_⟩
  apply N.mono _ h₃
  refine to_good hF (h₁.trans h₂) (Subset.trans hFD hDJ) ?_ τ c
  intro v u x w
  exact hj (fun z hz => (mixed_args v u x w z hz).mono he') (hall _)

end Pattern

theorem single_pattern (j m a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b)
    (hp : Propagation (j-1) (j+1)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ f : Word m → Domain p a b → ℝ, (∀ u, NP j L (f u)) →
      eps L ≤ Cube.pr (fun y : Fin m → Domain p a b =>
        (∑ u : Word m, f u (∑ i ∈ u, y i)) = 0) →
      ∀ τ : Fin j → Fin m, ∃ F : Finset (Domain p a b → ℝ), Dict (j-1) (L^C) F ∧
        ∀ x, N (j-1) (L^C) F {x} (∑ u : Word m, if ∀ i, τ i ∈ u then f u x else 0) := by
  obtain _|e := j
  · omega
  obtain ⟨r,hr,h⟩ := Pattern.moments_good e m hp
  obtain ⟨s,hs,g⟩ := he
  refine ⟨r*s,Nat.mul_pos hr hs,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := h L hL
  obtain ⟨Q,hQ⟩ := g _ (hL.trans (le_pow hr))
  refine ⟨max P Q,?_⟩
  intro p _ hlarge f hf hpr τ
  have hk (x : Domain p a b) : p^a • x = 0 := by
    ext i
    simp [nsmul_eq_mul]
  obtain ⟨F,hF,hgood⟩ := hP ((le_max_left _ _).trans hlarge) hk f hf hpr
  rw [pow_mul]
  exact hQ ((le_max_right _ _).trans hlarge) hF (Pattern.moment f τ) (hgood τ)

#print axioms Pattern.moments_good
#print axioms single_pattern
end Cyclic.Orders.Agreement
