import OrdersMomentsNearFourSeparateProject

/-! Convert the sup-norm error space to a Euclidean one before removing
short periods. The two changes cost only a fixed dyadic exponent. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Separate

open Sharp (eps)
variable {G : Type} [AddCommGroup G] {d A C n : ℕ} {M R : ℝ}

def euclid (π : Vec d →+ G) (M : ℝ) : EuclideanSpace ℝ (Fin d) →+ G where
  toFun x := π (M • x.ofLp)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

lemma euclid_down (π : Vec d →+ G) (hM : 1 ≤ M) (hd : (d:ℝ) ≤ M) (x : G)
    (hx : Close π 1 x) : Close (euclid π M) 1 x := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hp := zero_lt_one.trans_le hM
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hz : ‖z‖ ≤ M := by
    apply le_of_sq_le_sq _ hp.le
    rw [EuclideanSpace.norm_sq_eq]
    have ht (i : Fin d) : ‖z.ofLp i‖^2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans hv)
    refine (sum_le_sum (s := univ) fun i _ => ht i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact hd.trans (le_self_pow₀ hM (by decide))
  refine ⟨M⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hz
  · change π (M • (M⁻¹ • v)) = π v
    rw [smul_inv_smul₀ hp.ne']

lemma euclid_up (π : Vec d →+ G) (hM : 0 ≤ M) (x : G)
    (hx : Close (euclid π M) R x) : Close π (M * R) x := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨M • z.ofLp,?_,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hM]
  refine mul_le_mul_of_nonneg_left ?_ hM
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hz)).mpr
    (fun i => (PiLp.norm_apply_le z i).trans hz)

lemma restore (hd : d ≤ 2^(A*n)) (hn : 1 ≤ n) :
    (2:ℝ)^(A*n) * (2^(C*n) + d * (2:ℝ)^(C*n)) ≤ (2:ℝ)^((A+(1+A)+C)*n) := by
  have hm : 1 ≤ (2:ℝ)^(A*n) := one_le_pow₀ (by norm_num)
  have h₂ : (2:ℝ) ≤ 2^(1*n) := le_self_pow₀ (by norm_num) (by omega)
  have h₁ : 1 + (d:ℝ) ≤ 2^((1+A)*n) := by
    rw [add_mul,pow_add]
    have h' : (d:ℝ) ≤ 2^(A*n) := by exact_mod_cast hd
    exact (add_le_add hm h').trans ((two_mul _).ge.trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  rw [add_mul (A+(1+A)),add_mul A,pow_add,pow_add,mul_assoc]
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)

end Separate

open Separate

theorem snap_of_separated (h : Separated) : Snap := by
  intro A hA
  obtain ⟨C,hC,hsep⟩ := h A hA
  refine ⟨A+(1+A)+C,by omega,fun n hn => ⟨0,?_⟩⟩
  intro p hp _ G _ d hd π S f hg
  let M := (2:ℝ)^(A*n)
  let R := (2:ℝ)^(C*n)
  let φ := euclid π M
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hd' : (d:ℝ) ≤ M := by unfold M; exact_mod_cast hd
  obtain ⟨W,L,hfar,hdown,hup⟩ := project φ (by unfold R; positivity : 0 ≤ R)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have he : finrank ℝ (↥Wᗮ) ≤ 2^(A*n) :=
    Wᗮ.finrank_le.trans (hfin.le.trans hd)
  have h₀ (x : G) (hx : Close π 1 x) := hdown x (euclid_down π hm hd' x hx)
  have hgood : Sharp.eps (A*n) ≤ Cube.pr (Good (reducedMap φ W L) S (L ∘ f)) :=
    hg.trans (Cube.pr_mono fun _ hq => good_down h₀ hq)
  obtain ⟨T,g,ht,heq,hg'⟩ := hsep n hn he (reducedMap φ W L) hfar S _ hgood
  refine ⟨T,g,ht,(eps_le (Nat.mul_le_mul_right n (by omega))).trans heq,?_⟩
  intro x hx
  have hs := hup (f x) (g x) (hg' x hx)
  rw [hfin] at hs
  exact (euclid_up π (zero_le_one.trans hm) _ hs).mono (restore hd (by omega))

#print axioms snap_of_separated
end Cyclic.Orders.NearFour.Metric
end
