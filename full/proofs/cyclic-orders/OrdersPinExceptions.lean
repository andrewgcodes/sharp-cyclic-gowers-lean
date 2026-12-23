import OrdersPinLists

/-! The bad-pair fraction is measured under the independent base
laws. Its price is the square of the peak, even after deletion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

lemma trim {a : ℝ} (h : 0 ≤ a) (P : Prop) :
    0 ≤ gate P * a ∧ gate P * a ≤ a := by
  unfold gate;split <;> simp [h]

theorem lists (μ : Law A) (ν : Law B) (ρ : Law C) {D : ℝ}
    (x : A → B → ℝ) (y : A → C → ℝ) (z : B → C → ℝ)
    (hx : ∀ a b, 0 ≤ x a b ∧ x a b ≤ D) (hy : ∀ a c, 0 ≤ y a c ∧ y a c ≤ D)
    (hz : ∀ b c, 0 ≤ z b c)
    (h₁ : ∀ a b, 0 < x a b → ρ.avg (fun c => y a c * z b c) ≤ 2)
    (h₂ : ∀ a c, 0 < y a c → ν.avg (fun b => x a b * z b c) ≤ 2)
    (bad : B → C → Prop) (h₃ : ∀ b c, ¬bad b c → μ.avg (fun a => x a b * y a c) ≤ 2)
    (u : I → A → B → Prop) (v : I → A → C → Prop)
    (F : B → C → Prop) (hs : ∀ i a b c, u i a b → v i a c → F b c)
    (g : I → A → B → C → ℝ) (hg : ∀ i a b c, 0 ≤ g i a b c)
    (ht : ∀ i a b c, 0 < g i a b c →
      u i a b ∧ v i a c ∧ g i a b c ≤ x a b * y a c * z b c) :
    (∑ i, μ.avg fun a => triangle ν ρ (g i a))^2 ≤
      4*(Fintype.card I:ℝ)^2 * (2*triangle ν ρ (fun b c => gate (F b c)) +
        D^2 * triangle ν ρ (fun b c => gate (bad b c))) := by
  let x' := fun i a b => gate (u i a b) * x a b
  let y' := fun i a c => gate (v i a c) * y a c
  have hX (i a b) : 0 ≤ x' i a b ∧ x' i a b ≤ x a b := trim (hx a b).1 _
  have hY (i a c) : 0 ≤ y' i a c ∧ y' i a c ≤ y a c := trim (hy a c).1 _
  refine multiple μ ν ρ x' y' z g (fun i a b => (hX i a b).1) (fun i a c => (hY i a c).1)
    hg ?_ ?_ ?_ _ _ D ?_
  · intro i a b c
    rcases (hg i a b c).eq_or_lt with he|hp
    · exact he.ge.trans (mul_nonneg (mul_nonneg (hX _ _ _).1 (hY _ _ _).1) (hz _ _))
    obtain ⟨hu,hv,ht'⟩ := ht i a b c hp
    simpa only [x',y',gate,if_pos hu,if_pos hv,one_mul] using ht'
  · intro i a b hab
    apply le_trans _ (h₁ _ _ (hab.trans_le (hX i a b).2))
    exact ρ.avg_mono fun c _ => mul_le_mul_of_nonneg_right (hY i a c).2 (hz b c)
  · intro i a c hac
    apply le_trans _ (h₂ _ _ (hac.trans_le (hY i a c).2))
    exact ν.avg_mono fun b _ => mul_le_mul_of_nonneg_right (hX i a b).2 (hz b c)
  · intro i b c
    exact charge μ (fun a => x a b) (fun a => y a c)
      (fun a => hx a b) (fun a => hy a c) (fun a => u i a b) (fun a => v i a c)
      (fun a => hs i a b c) (h₃ b c)

theorem force_mass {δ P D q ε M : ℝ} (hp : 0 < P)
    (hδ : 0 ≤ δ) (hl : δ/2 ≤ M)
    (hs : M^2 ≤ 4*P^2*(2*q+D^2*ε)) (he : 32*P^2*D^2*ε ≤ δ^2) :
    δ^2/(64*P^2) ≤ q := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hl 2,hs,he]

#print axioms lists
#print axioms force_mass
end Degrees
end Cyclic.Orders.Joint.Pin
end
