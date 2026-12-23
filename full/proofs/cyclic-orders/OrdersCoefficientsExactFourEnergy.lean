import OrdersCoefficientsExactFourMoment

/-! Positivity and Fourier support convert the fourth moment to
a count of internal quadruples with the prescribed box error. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Spectral
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n d b k : ℕ} [NeZero p] {f : ZMod p → ℂ} {P : Finset (ZMod p)}
  {D : ZMod p → Prop} {ξ : ZMod p → ZMod p} {w : ZMod p → ℝ} {U₀ : Fin d → ZMod p}

lemma gate_upper (hw : Kernel U₀ b k w) (Q : Prop) (x : ZMod p) :
    (𝔼 y, (w y:ℂ) * gate Q x y).re ≤ @ite ℝ (Q ∧ InBox U₀ k x) (Classical.propDecidable _) 1 0 := by
  by_cases h : Q
  · simp only [gate,h,if_true,true_and]
    have he : (𝔼 y, (w y:ℂ)*conj (chi x y)) =
        conj (𝔼 y, (w y:ℂ)*chi x y) := by simp only [conj_expect,map_mul,Complex.conj_ofReal]
    rw [he,Complex.conj_re]
    split
    next =>
      apply (Complex.re_le_norm _).trans
      apply (RCLike.norm_expect_le (K := ℂ)).trans
      simp only [norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (hw.pos _),hw.mean,le_refl]
    next h' =>
      rw [show (𝔼 y, (w y:ℂ)*chi x y) = 0 from by_contra fun hh => h' (hw.support _ hh)]
      exact le_rfl
  · simp [gate,h]

def matchBox (D : ZMod p → Prop) (ξ : ZMod p → ZMod p) (U₀ : Fin d → ZMod p) (k : ℕ)
    (q : ZMod p × ZMod p × ZMod p) : Prop :=
  let h := q.1
  let x := q.2.1
  let z := q.2.2
  ((D x ∧ D (x+h)) ∧ (D z ∧ D (z+h))) ∧
    InBox U₀ k (ξ x - ξ (x+h) - (ξ z - ξ (z+h)))

lemma weighted_four (hw : Kernel U₀ b k w) (D : ZMod p → Prop) (ξ : ZMod p → ZMod p) :
    (𝔼 y, w y * U 2 (graphPhase D ξ y)^4) ≤ Cube.pr (matchBox D ξ U₀ k) := by
  let g := fun y => graphPhase D ξ y
  have he : ((𝔼 y, w y * U 2 (g y)^4 : ℝ):ℂ) =
      𝔼 h, 𝔼 x, 𝔼 z, 𝔼 y, (w y:ℂ) * (delta h (g y) x * conj (delta h (g y) z)) := by
    simp only [Complex.ofReal_expect,Complex.ofReal_mul,U3.Analytic.phase_four,mul_expect]
    rw [expect_comm]
    apply expect_congr rfl
    intro h _
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    rw [expect_comm]
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.re_expect] at hr
  change (𝔼 y, w y * U 2 (g y)^4) ≤ _
  rw [hr,pr_expect,← univ_product_univ,expect_product]
  apply expect_le_expect
  intro h _
  rw [← univ_product_univ,expect_product]
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro z _
  have hg (a y) : g y a = gate (D a) (ξ a) y := rfl
  simp only [delta,hg,gate_sub,← Complex.re_expect]
  exact gate_upper hw _ _

theorem many (hf : Bdd f) (hD : eps n ≤ Cube.pr D) (h : RowMass n D f ξ P)
    (hw : Kernel U₀ b k w) (hp : ∀ x ∈ P, InBox U₀ b x) :
    eps ((n+1+n)*4) ≤ Cube.pr (matchBox D ξ U₀ k) :=
  (moment hf hD h hw hp).trans (weighted_four hw D ξ)

#print axioms many
end Cyclic.Orders.NearFour.Exact.Spectral
end
