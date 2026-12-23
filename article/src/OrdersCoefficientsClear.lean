import OrdersCoefficientsLocal
import OrdersCoefficientsNet
import OrdersNetworkUses

/-! Clear three denominators for a single relation. The metric error is
never enumerated and only a common scaling of its three terms occurs. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Net
open Finset Denom.Exact Short
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {t s d j k L K u : ℕ} {B : Balls V}

omit [Module ℚ V] in
lemma triple_clear {X Y Z : Fin d → V} {x y z : V}
    (hx : RBox s X x) (hy : RBox s Y y) (hz : RBox s Z z) :
    ∃ (D : ℕ) (a b c : Fin d → ℤ), 0 < D ∧ D ≤ 2^(3*s) ∧
      Network.Small (2^(3*s)) a ∧ Network.Small (2^(3*s)) b ∧ Network.Small (2^(3*s)) c ∧
      D • x = ev X a ∧ D • y = ev Y b ∧ D • z = ev Z c := by
  obtain ⟨l,a,hl,hl',ha,hx⟩ := hx
  obtain ⟨m,b,hm,hm',hb,hy⟩ := hy
  obtain ⟨n,c,hn,hn',hc,hz⟩ := hz
  let w := fun (k : ℕ) (a : Fin d → ℤ) i => (k:ℤ)*a i
  have h (r t : ℕ) (z : Fin d → ℤ) (hr : r ≤ 2^s) (ht : t ≤ 2^s)
      (h : ∀ i, (z i).natAbs ≤ 2^s) : Network.Small (2^(3*s)) (w (r*t) z) := by
    rw [show 3*s = (s+s)+s by omega]
    exact scale_bound h (by rw [pow_add]; exact Nat.mul_le_mul hr ht)
  refine ⟨l*m*n,w (m*n) a,w (l*n) b,w (l*m) c,by positivity,?_,
    h _ _ a hm' hn' ha,h _ _ b hl' hn' hb,h _ _ c hl' hm' hc,?_,?_,?_⟩
  · rw [show 3*s = s+s+s by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hl' hm') hn'
  · rw [show l*m*n = m*n*l by ring,mul_smul,hx,ev_scale]
  · rw [show l*m*n = l*n*m by ring,mul_smul,hy,ev_scale]
  · rw [mul_smul,hz,ev_scale]

lemma unscale (hB : Lift.Stable B) {D : ℕ} (hp : 0 < D) (hd : D ≤ 2^s)
    {W : Fin k → V} {x : V} (h : Thick B u (RBox K W) (D • x)) :
    Thick B u (RBox (s+K) W) x := by
  obtain ⟨y,⟨m,z,hm,hb,hz,he⟩,h⟩ := h
  have hD : (D:ℚ) ≠ 0 := by positivity
  refine ⟨(D:ℚ)⁻¹ • y,⟨D*m,z,Nat.mul_pos hp hm,by rw [pow_add]; exact Nat.mul_le_mul hd hb,
    fun j => (hz j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)),?_⟩,?_⟩
  · rw [Nat.mul_comm,mul_smul,← Nat.cast_smul_eq_nsmul ℚ D,smul_inv_smul₀ hD,he]
  · have hx := hB (D:ℚ)⁻¹ h
    rwa [smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hD] at hx

def lists (P : Fin j → V) (M : (Fin d → ℚ) →ₗ[ℚ] V) : Fin (d+j) → V :=
  Fin.append (fun i => M (Pi.single i 1)) P

lemma list_box (P : Fin j → V) (M : (Fin d → ℚ) →ₗ[ℚ] V)
    {a : Fin d → ℚ} (ha : SmallVec (2^L) a) : RBox L (lists P M) (M a) := by
  rw [map_columns M a]
  exact RBox.left P (P := fun i => M (Pi.single i 1))
    (box_eval ha (fun i => M (Pi.single i 1)))

def goodInt (B : Balls V) (t s u K : ℕ) (W : Fin k → V) (X Y Z : Fin d → V) :=
  ∀ a b c, Network.Small (2^s) a → Network.Small (2^s) b → Network.Small (2^s) c →
    B.near t (ev X a + ev Y b + ev Z c) → Thick B u (RBox K W) (ev X a)

lemma good_of_int (hB : Lift.Stable B) (P : Fin j → V) (W : Fin k → V)
    (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V)
    (h : goodInt B t (3*(L+L+1)) u K W (lists P M₁) (lists P M₂) (lists P M₃)) :
    Good B t L P u (3*(L+L+1)+K) W M₁ M₂ M₃ := by
  rintro x y z hx hy hz ⟨v,hv,he⟩
  have hv' : RBox L (lists P M₂) v :=
    box_embed (Fin.natAddEmb d) (fun i => Fin.append_right _ _ i) hv
  have h₁ := (list_box P M₁ hx).mono (by omega : L ≤ L+L+1)
  have h₂ := (list_box P M₂ hy).add hv'.neg
  have h₃ := (list_box P M₃ hz).neg.mono (by omega : L ≤ L+L+1)
  obtain ⟨D,a,b,c,hD,hd,ha,hb,hc,e₁,e₂,e₃⟩ := triple_clear h₁ h₂ h₃
  apply unscale hB hD hd
  rw [e₁]
  apply h a b c ha hb hc
  rw [← e₁,← e₂,← e₃,← smul_add,← smul_add,← Nat.cast_smul_eq_nsmul ℚ D]
  apply hB
  convert he using 1
  abel

#print axioms good_of_int
end Cyclic.Orders.Coefficients.Net
end
