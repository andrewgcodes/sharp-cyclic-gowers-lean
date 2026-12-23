import OrdersGowersNormalizeDefs

/-! Integral reflection preserves the exact period. The only change
in correlation is the positive scalar used for the joint norm bound. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Nil Gowers
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {N k d B D : ℕ} [NeZero N] {f g : ZMod N → ℂ} {η t L : ℝ}

theorem realize {G : Model d} (hd : d ≤ D) (hk : G.step = k) (hG : G.Realized)
    {a : Vec d} (ha : G.Linear N a) (hi : ∀ i : ℕ, 0 < i → i < N → ¬ integral (G.pow a i))
    {F : Vec d → ℂ} (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    (he : ∀ x, F (G.orbit a x) = g x) (hc : η ≤ corr f g)
    (ht : 0 ≤ t) (hs : t * (1+L) ≤ 1) : Output k D f (t * η) := by
  have hconj : G.Decoder 1 L (fun x => conj (F x)) := by
    refine ⟨fun x => by rw [Complex.norm_conj]; exact hF.1 x,fun x y => ?_⟩
    rw [← map_sub,Complex.norm_conj]
    exact hF.2 x y
  have hscaled := hconj.scale (t:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg ht,mul_one] at hscaled
  obtain ⟨R,hR,hb,hl⟩ := hscaled.quotient (mul_nonneg ht hL)
  refine ⟨d,hd,G,hk,hG,G.ofVec a,(G.linear_iff _).mp ha,?_,R,
    ⟨t*L,mul_nonneg ht hL⟩,hl,G.word_lipschitz hl,?_,?_⟩
  · intro i h₁ h₂
    exact fun h => hi i h₁ h₂ ((G.linear_iff a).mpr h)
  · intro x
    change ‖R x‖ + t*L ≤ 1
    linarith [hb x]
  have hterm (x : ZMod N) : f x * conj (R (QuotientGroup.mk (G.ofVec a ^ x.val))) =
      (t:ℂ) * (f x * g x) := by
    rw [← G.ofVec_pow]
    change f x * conj (R (G.project (G.orbit a x))) = _
    rw [hR,he,map_mul,Complex.conj_ofReal,Complex.conj_conj,mul_left_comm]
  simp_rw [hterm]
  rw [← Finset.mul_expect,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hc ht

theorem normalized_test (h : Normalize k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N B : ℕ} [NeZero N] {f g : ZMod N → ℂ} {η t : ℝ},
      2 ≤ B → Tracked k B g → η ≤ corr f g → 0 ≤ t → t * (1+(B:ℝ)^C) ≤ 1 →
        Output k (B^C) f (t*η) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro N B _ f g η t hB hg hc ht hs
  obtain ⟨d,hd,G,hk,hG,u,hu,hi,F,hF,he⟩ := hg
  obtain ⟨e, J, he', hJ, hr, π, hπ, hl⟩ := h hB hd G hk hG
  obtain ⟨R,hR,hx⟩ := hl F hF
  apply realize he' hJ hr (a := π.toFun u) _ _ hR (by positivity) _ hc ht hs
  · rw [Model.Linear,← π.pow,hπ]
    exact hu
  · intro i h₁ h₂
    rw [← π.pow,hπ]
    exact hi i h₁ h₂
  · intro x
    rw [Model.orbit,← π.pow,hx]
    exact he x

#print axioms realize
#print axioms normalized_test
end Cyclic.Orders.Normalization
end
