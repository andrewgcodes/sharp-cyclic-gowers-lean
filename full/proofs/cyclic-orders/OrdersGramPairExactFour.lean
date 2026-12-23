import OrdersGramPairExactFourBias

/-! From a weighted local derivative bias to the skew test (8).
We compare the original and reversed Gram matrices directly. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.GramPair
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open U3.Analytic (row row_unit)

lemma scale {j n : ℕ} (hj : 1 ≤ j) (hn : 8*j ≤ n) :
    eps (8*j) + (6*((2:ℝ)^j*eps n) + 4*eps n) ≤ eps j ^ 2 := by
  have h₀ : eps (8*j) ≤ eps (j*2+5) := eps_le (by omega)
  have h₁ : eps n ≤ eps (j*2+5) := eps_le (by omega)
  have h₂ : (2:ℝ)^j*eps n ≤ eps (j*2+5) := by
    apply (mul_le_mul_of_nonneg_left (eps_le (show j+(j*2+5) ≤ n by omega))
      (show (0:ℝ) ≤ 2^j by positivity)).trans_eq
    rw [eps,eps,pow_add]
    field_simp
  have h₃ : eps (j*2+5) = eps j ^ 2 / 32 := by
    rw [← eps_pow,eps,eps,pow_add,div_mul_eq_div_div]
    norm_num
  linarith [sq_nonneg (eps j)]

theorem weyl {p m r j n L : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {w f : ZMod p → ℝ}
    {b : ZMod p → Vec m} {guard : ZMod p → ℂ}
    (u : ZMod p) (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ)
    (hj : 1 ≤ j) (hn : 8*j ≤ n)
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hb : Stable ((2:ℝ)^j) b guard) (hc : ∀ h, Congruent γ h (b h))
    (h : eps j ≤ 𝔼 a, ‖guard a‖^2 * Test.bias γ w f (a,u) (fun l => B l (b a))) :
    ∃ c d : ZMod p → ℂ, (∀ t, ‖c t‖ ≤ 1) ∧ (∀ v, ‖d v‖ ≤ 1) ∧
      eps (8*j) ≤ ‖𝔼 t, 𝔼 v, (w t:ℂ) * (w v:ℂ) * c t * d v *
        e (B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t))‖ := by
  rw [trial_eq] at h
  obtain ⟨x,_,hx⟩ := exists_le_of_le_expect univ_nonempty h
  let g := fun a => row f u (x+a)
  let U := forward γ B b guard g
  let V := reflected γ B b guard g
  let c := orient (row f u) x
  let d := fun v => conj (c v)
  have hg : Glue.unit g := fun a => row_unit hf u (x+a)
  have hU (t a) : ‖U t a‖ ≤ 1 := op_bound (hb.2.2.1 a) _ (hg (a+t))
  have hV (t a) : ‖V t a‖ ≤ 1 := op_bound (hb.2.2.1 a) _ (hg (a-t))
  have hct : ∀ t, ‖c t‖ ≤ 1 := orient_bound (row_unit hf u) x
  have hd (v) : ‖d v‖ ≤ 1 := by rw [show d v = conj (c v) from rfl,Complex.norm_conj]; exact hct v
  have hlo : eps j ^ 2 ≤ ‖test w c d (fun t v => pair (U t) (U v))‖ :=
    lower hb.2.2.1 (row_unit hf u) (eps_pos j).le hx
  have hcomp := compare (fun t => (hw.pos t).le) hw.mean hct hd
    (show 0 ≤ 6*((2:ℝ)^j * eps n) from by have := eps_pos n; positivity)
    hw.leakage (K := fun t v => pair (U t) (U v))
    (J := fun t v => skew γ B t v * pair (V v) (V t))
    (fun t v => pair_bdd (hU t) (hU v))
    (fun t v => mul_bdd (exp_unit _).le (pair_bdd (hV v) (hV t)))
    (fun _ _ ht hv => local_gram B (by positivity) (eps_pos n).le hb hc hg ht hv)
  obtain ⟨a,b',ha,hb',hfz⟩ := freeze w hct hV (skew γ B)
  refine ⟨a,b',ha,hb',le_trans ?_ hfz⟩
  change eps (8*j) ≤ ‖test w c d (fun t v => skew γ B t v * pair (V v) (V t))‖
  linarith only [hlo,hcomp,scale hj hn]

#check weyl
#print axioms weyl
end Cyclic.Orders.NearFour.Exact.GramPair
end
