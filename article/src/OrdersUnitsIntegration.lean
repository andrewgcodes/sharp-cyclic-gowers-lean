import OrdersUnitsDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Quotient

/-! Integrate a Lie subspace by descending the filtration. The adjoint
action preserves the subspace by differentiation. Modulo the next
layer of that subspace the exponentials commute, so the product formula
for exponentials gives the addition law there. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units
open Filter Topology
set_option autoImplicit false

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

lemma diff_mem (W : Submodule ℝ E) {f g : ℝ → E} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, g t ∈ W) (t : ℝ) : f t - f 0 ∈ W := by
  let : IsClosed (W : Set E) := W.closed_of_finiteDimensional
  let p := W.mkQ.toContinuousLinearMap
  have hp (t : ℝ) : HasDerivAt (p ∘ f) 0 t := by
    have he : p (g t) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hg t)
    rw [← he]
    exact p.hasFDerivAt.comp_hasDerivAt t (h t)
  have he : p (f t) = p (f 0) :=
    is_const_of_deriv_eq_zero (fun u => (hp u).differentiableAt) (fun u => (hp u).deriv) t 0
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change p (f t - f 0) = 0
  rw [map_sub,he,sub_self]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
lemma pow_mod (K : Subgroup H) (a b : H)
    (hn : ∀ n : ℕ, ∀ k ∈ K, (b^n)⁻¹ * k * b^n ∈ K)
    (hc : ∀ n : ℕ, b⁻¹ * ((a^n)⁻¹ * b * a^n) ∈ K) (n : ℕ) :
    (a^n * b^n)⁻¹ * (a*b)^n ∈ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := K.mul_mem (hn n _ (hc n)) ih
    convert h using 1
    rw [pow_succ' a,pow_succ' b,pow_succ' (a*b)]
    generalize a^n = u, b^n = v, (a*b)^n = w
    group

structure Integration (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group H] [TopologicalSpace H] where
  exp : E ≃ₜ H
  zero : exp 0 = 1
  neg : ∀ x, exp (-x) = (exp x)⁻¹
  nat : ∀ (n : ℕ) x, exp ((n:ℝ) • x) = exp x ^ n
  trotter : ∀ x y, Tendsto (fun n : ℕ =>
    (exp ((n:ℝ)⁻¹ • x) * exp ((n:ℝ)⁻¹ • y))^n) atTop (𝓝 (exp (x+y)))
  layer : ℕ → Submodule ℝ E
  base : ∀ x, x ∈ layer 1
  finite : ∃ k : ℕ, ∀ n ≥ k, ∀ x ∈ layer n, x = 0
  anti : Antitone layer
  mul : ∀ n, ∀ x ∈ layer n, ∀ y ∈ layer n, exp.symm (exp x * exp y) ∈ layer n
  br : E → E → E
  higher : ∀ n x, ∀ y ∈ layer n, br x y ∈ layer (n+1)
  adj : E → E → E
  adj_exp : ∀ x y, exp (adj x y) = exp x * exp y * (exp x)⁻¹
  adj_deriv : ∀ x y (t : ℝ), HasDerivAt (fun u : ℝ => adj (u • x) y)
    (adj (t • x) (br x y)) t

namespace Integration
variable (D : Integration E H) (S : Submodule ℝ E)
  (hs : ∀ x ∈ S, ∀ y ∈ S, D.br x y ∈ S)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup H] in
@[simp] lemma adj_zero (y : E) : D.adj 0 y = y := by
  apply D.exp.injective
  rw [D.adj_exp,D.zero,one_mul,inv_one,mul_one]

omit [IsTopologicalGroup H] in
include hs in
theorem adj_sub (x : E) (hx : x ∈ S) (n : ℕ) (y : E) (hy : y ∈ S)
    (hl : y ∈ D.layer n) : D.adj x y - y ∈ S ⊓ D.layer (n+1) := by
  obtain ⟨k,hk⟩ := D.finite
  suffices h : ∀ m i : ℕ, k ≤ m+i → ∀ z ∈ S, z ∈ D.layer i →
      ∀ t : ℝ, D.adj (t • x) z - z ∈ S ⊓ D.layer (i+1) by
    simpa only [one_smul] using h k n (by omega) y hy hl 1
  intro m
  induction m with
  | zero =>
    intro i hi z _ hz t
    rw [hk i (by omega) z hz]
    have ha : D.adj (t • x) 0 = 0 := by
      apply D.exp.injective
      rw [D.adj_exp,D.zero,mul_one,mul_inv_cancel]
    rw [ha,sub_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    intro i hi z hzs hz t
    let W := S ⊓ D.layer (i+1)
    have hb : D.br x z ∈ W := ⟨hs x hx z hzs,D.higher i x z hz⟩
    have ha (u : ℝ) : D.adj (u • x) (D.br x z) ∈ W := by
      have he := ih (i+1) (by omega) _ hb.1 hb.2 u
      have hh : D.adj (u • x) (D.br x z) - D.br x z ∈ W :=
        ⟨he.1,D.anti (Nat.le_succ _) he.2⟩
      simpa only [sub_add_cancel] using W.add_mem hh hb
    simpa only [zero_smul,adj_zero] using diff_mem W (D.adj_deriv x z) ha t

end Integration
end Cyclic.Orders.Nil.Units
end
