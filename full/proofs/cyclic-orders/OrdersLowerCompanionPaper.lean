import OrdersLowerCompanionOn

/-! The two finite sets and all three labels at a common scale.
The real threshold K₀ and the subset exponent C are arbitrary. -/
noncomputable section
namespace Cyclic.Orders.Companion
open scoped Classical BigOperators
set_option autoImplicit false

theorem sharpness_on (k : ℕ) (hk : 2 ≤ k) (C : ℝ) (hC : 1 ≤ C) (K₀ : ℝ) :
    ∃ K : ℝ, K₀ < K ∧ 2 ≤ K ∧
      ∃ n b p r : ℕ, 0 < n ∧ 0 < r ∧ 4 ∣ b ∧ b^n < p ∧ p < 2*b^n ∧
      ∃ (hb : 0 < b) (hp : Nat.Prime p),
        letI : NeZero b := ⟨hb.ne'⟩
        letI : NeZero p := ⟨hp.ne_zero⟩
        (∃ (A : Finset (Fin n → ZMod b)) (q : ↥A → Fin r → ℤ), VectorOn k C K A q) ∧
        (∃ (A : Finset (ZMod p)) (q : ↥A → Fin r → ℤ) (f : ↥A → ℤ),
          VectorOn k C K A q ∧ ScalarOn k C K A f) := by
  obtain ⟨K,hgt,hK,n,b,p,r,hn,hr,h4,hlo,hhi,hb,hp,h⟩ := sharpness k hk C hC ⌈K₀⌉₊
  have ht : K₀ < (K:ℝ) := (Nat.le_ceil K₀).trans_lt (Nat.cast_lt.mpr hgt)
  have hk' : 1 ≤ k := by omega
  have hK' : 0 < K := by omega
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨A,q,hq⟩,⟨B,v,f,hv,hf⟩⟩ := h
  exact ⟨K,ht,by exact_mod_cast hK,n,b,p,r,hn,hr,h4,hlo,hhi,hb,hp,
    ⟨_,_,hq.restrict hk' hK'⟩,⟨_,_,_,hv.restrict hk' hK',hf.restrict hk'⟩⟩

#print axioms sharpness_on
end Cyclic.Orders.Companion
end
