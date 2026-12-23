import OrdersFlagDefs
import OrdersGowersFlagTrack
import OrdersOrderedNearFour

/-! Average fourth mass on the locally tracked frequencies is sufficient
to choose an actual single graph. The converse costs the four powers
of the threshold and the density of the event. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour
open NearFour.Exact (Congruent Bohr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p r m d n j : ℕ} [NeZero p]
  {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ}

def Tracked (n : ℕ) (γ : Fin m → ZMod p) (χ : Fin d → ZMod p)
    (Z : ZMod p → Vec m) (T : Tensor r m) (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ)
    (h : X p r) (ξ : ZMod p) : Prop :=
  ∀ y, Bohr γ (eps n) y → Bohr χ (eps n) y →
    ∃ i : ℤ, |(ξ.val:ℝ)*y.val/p -
      (T (Z ∘ h) + ∑ k, b k h) (centered γ y) - i| ≤
        2^n * max ‖centered γ y‖ ‖centered χ y‖

structure MassGraph (n : ℕ) (f : ZMod p → ℂ)
    (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (Z : ZMod p → Vec m)
    (T : Tensor r m) (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ) : Prop where
  lifts : Lifts n Z
  char : ∀ x, Congruent γ x (Z x)
  clock : ∃ i, γ i = 1
  proper : Proper b
  mass : eps n ≤ 𝔼 h, Weights.amount (der f h) (Tracked n γ χ Z T b h)

omit [NeZero p] in
lemma Tracked.mono {h : X p r} {ξ : ZMod p}
    (ht : Tracked n γ χ Z T b h ξ) (hle : n ≤ j) : Tracked j γ χ Z T b h ξ := by
  intro y hy hz
  obtain ⟨i,hi⟩ := ht y (hy.mono (eps_le hle)) (hz.mono (eps_le hle))
  exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle)
    ((norm_nonneg _).trans (le_max_left _ _)))⟩

theorem MassGraph.extract (h : MassGraph n f γ χ Z T b) (hf : Bdd f) (hj : n+1 ≤ j) :
    ∃ E ξ, Graph j f γ χ Z T b E ξ := by
  let P := Tracked n γ χ Z T b
  let E := fun x => eps (n+1) ≤ Weights.amount (der f x) (P x)
  have hd (x : X p r) : Bdd (der f x) := by
    intro y
    rw [der,corner,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => (norm_twist _ _).le.trans (hf _)
  have he (x) : Weights.amount (der f x) (P x) ≤ (if E x then (1:ℝ) else 0) + eps (n+1) := by
    split
    · exact (Weights.amount_le (hd x) _).trans (le_add_of_nonneg_right (eps_pos _).le)
    next hx => rw [zero_add]; exact (not_le.mp hx).le
  have hu := h.mass.trans (expect_le_expect fun x _ => he x)
  rw [expect_add_distrib,Fintype.expect_const,← pr_expect] at hu
  have hhalf : eps (n+1) = eps n / 2 := by rw [eps,eps,pow_succ,div_div]
  have hp : eps (n+1) ≤ Cube.pr E := by linarith only [hu,hhalf]
  choose! ξ hξ hbig using fun x (hx : E x) => Weights.choose (hd x) (Nat.succ_pos n) hx
  have hl := (Nat.le_succ n).trans hj
  exact ⟨E,ξ,h.lifts.mono hl,h.char,h.clock,h.proper,(eps_le hj).trans hp,
    fun x hx => (eps_le hj).trans (hbig x hx),fun x hx => (hξ x hx).mono hl⟩

theorem choose_graph (_hn : 1 ≤ n) (hf : Bdd f) (h : MassGraph n f γ χ Z T b) :
    ∃ E ξ, Graph (n+2) f γ χ Z T b E ξ :=
  h.extract hf (by omega)

theorem Graph.massGraph {E : X p r → Prop} {ξ : X p r → ZMod p}
    (h : Graph n f γ χ Z T b E ξ) : MassGraph (5*n) f γ χ Z T b := by
  have hl : n ≤ 5*n := by omega
  refine ⟨h.lifts.mono hl,h.char,h.clock,h.proper,?_⟩
  have he (x) : (if E x then (1:ℝ) else 0) * eps n ^ 4 ≤
      Weights.amount (der f x) (Tracked (5*n) γ χ Z T b x) := by
    split
    next hx =>
      rw [one_mul]
      exact (pow_le_pow_left₀ (eps_pos _).le (h.heavy x hx) 4).trans
        (Weights.single_le (Tracked.mono (h.tracks x hx) hl))
    next => rw [zero_mul]; exact Weights.amount_nonneg _
  have hsum := expect_le_expect (s:=univ) fun x _ => he x
  rw [←expect_mul,←pr_expect] at hsum
  have h5 : eps (5*n) = eps n * eps n^4 := by
    rw [show 5*n = n + n*4 by omega,Ordered.eps_add',eps_pow]
  rw [h5]
  exact (mul_le_mul_of_nonneg_right h.popular (by positivity : 0 ≤ eps n ^ 4)).trans hsum

#print axioms choose_graph
#print axioms MassGraph.extract
#print axioms Graph.massGraph
end Cyclic.Orders.Flag
end
