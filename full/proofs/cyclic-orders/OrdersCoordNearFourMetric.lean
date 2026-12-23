import OrdersCoordNearFourAlign
import OrdersApexNearFourMetric

/-! From a one-site distance to transport at both clock lifts. The
bounds depend polynomially on a single radius enclosing the candidate
box and the two dimensions. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open scoped Matrix Classical
set_option autoImplicit false
variable {R d δ : ℝ} {r s p N : ℕ}

lemma small_radius (hR : 16 ≤ R) (hd : 0 ≤ d) (hle : R^26*d ≤ 1) :
    (2*R+2)*d < 1 ∧ 2*d < 1 := by
  have h : 2*R+2 < R^26 := lt_of_lt_of_le (by nlinarith : 2*R+2 < R^2)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have h' : (2*R+2)*d < 1 := by
    rcases hd.eq_or_lt with rfl | hpos
    · simp
    exact (mul_lt_mul_of_pos_right h hpos).trans_le hle
  exact ⟨h',by nlinarith⟩

lemma radius_cost (C : ℕ) (hR : 16 ≤ R) (hδ : δ ≤ (R^(C+26))⁻¹) :
    R^26*(R^C*δ) ≤ 1 := by
  rw [← mul_assoc,← pow_add,add_comm 26]
  have hp : 0 < R := by linarith
  exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

lemma size_bounds (hR : 16 ≤ R) (hr : (r:ℝ)+s+2 ≤ R) :
    ((shear (r+1) s).dim 1:ℝ) ≤ R^4 ∧ (Fintype.card (Letter (r+1) s):ℝ) ≤ R^4 := by
  have hpow : 5*R^2 ≤ R^4 := by
    have hle : 5 ≤ R^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg R)).trans_eq (by ring)
  have hs : (r:ℝ)+1+s+1 ≤ R := by linarith
  have hq : (r:ℝ)+1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) s]
  constructor
  · refine (Nat.cast_le.mpr (shear_dim (r+1) s 1)).trans ?_
    push_cast
    exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
      (by norm_num)) (mul_le_mul_of_nonneg_left hs (by norm_num))).trans
        (le_trans (by nlinarith) hpow)
  rw [Letter.card]
  push_cast
  have hh := pow_le_pow_left₀ (by positivity) hq 2
  exact le_trans (by nlinarith) hpow

lemma matrix_input (G : Gate r s) (u : Vec (r+1)) :
    (shear (r+1) s).matrix 1 (G.toShearHom.atOne u) 0 = G.B u :=
  congrFun ((shear (r+1) s).matrix_coords 1 (G.valid u)) 0

lemma gap_symm (G : Gate r s) (v v' : Vec r) (t t' : ZMod p) :
    G.gap v t v' t' = G.gap v' t' v t :=
  Nil.Model.dist_symm _ _ _

theorem metric_transport :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {r s N p : ℕ} [NeZero p] (G : Gate r s)
      {R : ℝ}, 16 ≤ R → (r:ℝ)+s+2 ≤ R → 2*(2:ℝ)^N+1 ≤ R →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ (R^(C+26))⁻¹ → ∀ (v v' : Vec r) (t t' : ZMod p),
        G.gap v t v' t' ≤ δ → G.Supports N v t v' t' (R^C*δ) := by
  obtain ⟨c,_,h⟩ := Pattern.displace
  refine ⟨4*c+6,by omega,?_⟩
  intro r s N p inst G R hR hr hb δ hδ hsmall v v' t t' hgap a
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have h2 : 2 ≤ R^4 := by nlinarith [pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)]
  obtain ⟨hd,hcard⟩ := size_bounds hR hr
  have hle : δ ≤ ((R^4)^c)⁻¹ := by
    rw [← pow_mul]
    apply hsmall.trans
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))
  obtain ⟨A,Λ,hA,hΛ,hi,he,hmat⟩ := h (shear (r+1) s) h2 hd hcard _ _ hgap hle
  rw [matrix_input,matrix_input] at hmat
  have hrad := small_radius hR (by positivity) (radius_cost _ hR hsmall)
  refine G.transport hA hΛ hi (by positivity) he hmat h1 hrad.1 (by positivity)
    ?_ a.property.1 (a.property.2.trans hb)
  apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
  rw [← pow_mul,pow_add]
  ring

#print axioms metric_transport
end Cyclic.Orders.NearFour.Gate
