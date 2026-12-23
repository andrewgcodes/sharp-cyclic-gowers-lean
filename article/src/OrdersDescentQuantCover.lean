import OrdersQuantDefs
import ShortSampleCover

/-! A coordinate grid covers the lattice quotient at a dyadic scale.
The bound is uniform in the period and in the coefficients of the map. -/
noncomputable section
namespace Cyclic.Orders.Fibre.Quant
open Nil
open Cyclic.Coord.Sampling (grid grid_close)
set_option autoImplicit false
variable {B d k : ℕ}

lemma box_dist {G : Model d} {M : ℝ} (h : G.ChartBound M)
    {x y : Vec d} (hx : InBox x) (hy : InBox y) :
    G.dist x y ≤ M^(G.step+1) * ‖y-x‖ := by
  have hi : ‖G.inv x‖ ≤ M := by simpa using h.inv_bound 1 le_rfl x hx.norm_le
  have he := h.mul M h.one y (G.inv x) x (G.inv x)
    (hy.norm_le.trans h.one) hi (hx.norm_le.trans h.one) hi
  rw [G.mul_inv, sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _),
    ← pow_succ'] at he
  exact (G.dist_displacement _ _).trans he

theorem mesh_size (hB : 2 ≤ B) {R : ℝ} (hR : R ≤ (2:ℝ)^B) :
    R * ((2:ℝ)^B)^(k+1) * (4*2^B) ≤ 2^((k+4)*B) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity))
    (by positivity)).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith only [hB]

theorem cover (hB : 2 ≤ B) (hd : d ≤ B) (G : Model d)
    (hG : G.ChartBound ((2:ℝ)^B)) {R : ℝ} (hR : 1 ≤ R) (hR' : R ≤ (2:ℝ)^B) :
    ∃ (J : ℕ) (c : Fin J → Vec d), J ≤ 2^((G.step+4)*B*B) ∧
      ∀ x : Vec d, ∃ j, R * G.dist x (c j) ≤ 1/(4*2^B) := by
  let N := 2^((G.step+4)*B)
  let e := (Fintype.equivFin (Fin d → Fin N)).symm
  refine ⟨_,fun i => grid (e i),?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    dsimp only [N]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)
  intro x
  obtain ⟨y,hy,hbox⟩ := G.fundamental x
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨v,hv,hclose⟩ := grid_close hN y hbox
  refine ⟨e.symm v,?_⟩
  dsimp only
  rw [e.apply_symm_apply, G.dist_congr hy (.refl _)]
  have hp : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ R * (((2:ℝ)^B)^(G.step+1) * ‖grid v - y‖) :=
      mul_le_mul_of_nonneg_left (box_dist hG hbox hv) hp.le
    _ ≤ R * (((2:ℝ)^B)^(G.step+1) * (1/(N:ℝ))) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using mesh_size (k := G.step) hB hR'

theorem lip_bound {J : ℕ} (hB : 2 ≤ B) (hJ : J ≤ 2^((k+4)*B*B)) :
    2*(1+(J:ℝ))*(2*2^B) ≤ (2:ℝ)^(B^(k+10)) := by
  have h : 1+(J:ℝ) ≤ 2^((k+4)*B*B+1) := by
    have h' : (J:ℝ) ≤ 2^((k+4)*B*B) := by exact_mod_cast hJ
    rw [pow_succ]
    linarith only [h',one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := (k+4)*B*B)]
  calc
    _ ≤ 2 * (2:ℝ)^((k+4)*B*B+1) * (2 * 2^B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ',← pow_succ',← pow_add,show B^(k+10) = B^(k+8) * B^2 by
        rw [← pow_add]]
      have h₀ : k+8 ≤ B^(k+8) :=
        (Nat.lt_two_pow_self (n := k+8)).le.trans (Nat.pow_le_pow_left hB _)
      apply pow_le_pow_right₀ (by norm_num)
      refine le_trans ?_ (Nat.mul_le_mul_right _ h₀)
      nlinarith only [hB, Nat.mul_le_mul_right B hB]

#print axioms cover
#print axioms lip_bound
end Cyclic.Orders.Fibre.Quant
end
