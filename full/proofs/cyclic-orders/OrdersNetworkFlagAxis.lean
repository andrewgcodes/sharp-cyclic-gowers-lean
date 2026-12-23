import OrdersNetworkFlagInsert
import OrdersGramPairFlag

/-! Apply the local estimate after rerooting along an arbitrary
coordinate. The fourth moment is taken before averaging the other
coordinates, so the test array may vary with all of them. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth


def Large (w : ZMod p → ℝ) (P : Finset (ZMod p)) : Prop :=
  ∀ ξ ∈ P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖

def Local : Prop :=
  ∀ {p : ℕ} [NeZero p] (P : Finset (ZMod p)) (F : ZMod p → ℂ), Bdd F →
    ∀ w : ZMod p → ℝ, Large w (P-P) → ∀ H : ZMod p → ZMod p → ℝ,
      (∀ y ξ, 0 ≤ H y ξ ∧ H y ξ ≤ 1) →
      (𝔼 y, ∑ ξ ∈ P, H y ξ * ‖hat (fun x => F (x+y) * conj (F x)) ξ‖^2)^4 ≤
        1024 * (𝔼 y, ∑ ξ ∈ P, (𝔼 z, w z * H (y+z) ξ)^2)

def spec (f : ZMod p → ℂ) : Array p r := fun h ξ => ‖hat (der f h) ξ‖^2

lemma spec_range {f : ZMod p → ℂ} (hf : Bdd f) : UnitRange (spec (r:=r) f) := by
  intro h ξ
  refine ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ?_⟩
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty (fun x _ => ?_))
  rw [norm_mul,Complex.norm_conj,norm_chi,mul_one,der,corner,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => (norm_twist _ _).le.trans (hf _)

lemma update_avg (i : Fin r) (g : X p r → ℝ) :
    (𝔼 h, 𝔼 y, g (Function.update h i y)) = 𝔼 h, g h := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect]
  exact expect_update i (fun h => (g h:ℂ))

omit [NeZero p] in
lemma update_add (h : X p r) (i : Fin r) (y z : ZMod p) :
    Function.update h i y + Pi.single i z = Function.update h i (y+z) := by
  funext j
  by_cases e : j=i <;> simp [e]

lemma in_axis (loc : Local) {f : ZMod p → ℂ} (hf : Bdd f) (i : Fin r)
    {P : Finset (ZMod p)} {w : ZMod p → ℝ} (hw : Large w (P-P))
    {H : Array p r} (hH : UnitRange H) :
    (𝔼 h, ∑ ξ ∈ P, H h ξ * spec f h ξ)^4 ≤ 1024 * massSq P (along w i H) := by
  rw [massSq,← update_avg i (fun h => ∑ ξ ∈ P, H h ξ * spec f h ξ),
    ← update_avg i (fun h => ∑ ξ ∈ P, along w i H h ξ ^ 2)]
  apply (expect_power _ (fun h => expect_nonneg (fun y _ => sum_nonneg
    (fun ξ _ => mul_nonneg (hH _ ξ).1 (sq_nonneg _)))) (by decide : 0 < 4)).trans
  rw [mul_expect]
  refine expect_le_expect fun h _ => ?_
  have ha := loc P (Gram.base f h i) (Gram.base_bdd hf _ _) w hw
    (fun y => H (Function.update h i y)) (fun y => hH _)
  have he (y) : der f (Function.update h i y) =
      fun x => Gram.base f h i (x+y) * conj (Gram.base f h i x) := by
    rw [Gram.der_update]
    exact funext fun _ => mul_comm _ _
  simpa only [spec,he,along,update_add] using ha

lemma step (loc : Local) {f : ZMod p → ℂ} (hf : Bdd f) {w : Fin r → ZMod p → ℝ}
    (hw : Valid w) {s : Word r} {i : Fin r} (hi : i ∉ s)
    {P : Finset (ZMod p)} (hl : Large (w i) (P-P)) :
    (massSq P (conv w s (spec f)))^4 ≤
      1024 * massSq P (conv w (insert i s) (spec f)) := by
  have h := in_axis loc hf i hl (unit_range s hw (spec_range hf))
  rw [energy,along_rev,← conv_insert hw hi] at h
  exact h.trans (mul_le_mul_of_nonneg_left (contract hw _ _ _) (by norm_num))

#print axioms step
end BoxSmooth
end Cyclic.Orders.Flag
end
