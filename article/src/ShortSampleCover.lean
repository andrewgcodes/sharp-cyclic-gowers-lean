import CoordFibreDefs
import Control

/-! Finite nets in a scaled quotient metric. We first use the canonical
unit box of representatives, then compare coordinate closeness with one
group displacement using the quantitative collection bound. -/

noncomputable section
namespace Cyclic.Coord
open Gowers.Glue
set_option autoImplicit false

variable {p k A B d N : ℕ}

theorem Fibre.Distance.mono [NeZero p] {ρ : DistFn p k}
    (h : Fibre.Distance A ρ) (hle : A ≤ B) : Fibre.Distance B ρ := by
  obtain ⟨d,hd,G,hG,g,hg,R,hR,hR',he⟩ := h
  refine ⟨d,hd.trans hle,G,?_,g,hg,R,hR,hR'.trans (pow_le_pow_right₀ (by norm_num) hle),he⟩
  exact fun i j l => (hG i j l).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hle))

namespace Sampling

def grid (v : Fin d → Fin N) : Vec d := fun j => (v j).val / (N:ℝ)

theorem grid_close (hN : 0 < N) (x : Vec d) (hx : InBox x) :
    ∃ v : Fin d → Fin N, InBox (grid v) ∧ ‖grid v - x‖ ≤ 1/(N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have ht (i) : ⌊x i * N⌋₊ < N :=
    (Nat.floor_lt (mul_nonneg (hx i).1 hp.le)).mpr
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hx i).2 hp)
  let v := fun i => (⟨⌊x i * N⌋₊,ht i⟩ : Fin N)
  refine ⟨v,fun i => ⟨by unfold grid; positivity,?_⟩,?_⟩
  · rw [grid,div_lt_iff₀ hp,one_mul]
    exact Nat.cast_lt.mpr (v i).isLt
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply,grid,abs_le]
    have hl := Nat.floor_le (mul_nonneg (hx i).1 hp.le)
    have hu := Nat.lt_floor_add_one (x i * N)
    change -(1 / (N:ℝ)) ≤ (↑⌊x i * N⌋₊:ℝ) / N - x i ∧
      (↑⌊x i * N⌋₊:ℝ) / N - x i ≤ 1 / N
    generalize ⌊x i * N⌋₊ = a at hl hu ⊢
    constructor <;> field_simp <;> linarith

theorem box_dist {G : Model d} {C : ℝ} (h : G.Control C) {x y : Vec d}
    (hx : InBox x) (hy : InBox y) : G.dist x y ≤ C^3 * ‖y - x‖ := by
  have hix : ‖G.inv x‖ ≤ C := by simpa using h.inv 1 le_rfl x hx.norm_le
  have he := h.mul_sub C h.one y (G.inv x) x (G.inv x)
    (hy.norm_le.trans h.one) hix (hx.norm_le.trans h.one) hix
  rw [G.mul_inv,sub_zero,sub_self,norm_zero,add_zero,← pow_succ'] at he
  exact (G.dist_displacement x y).trans he

theorem collection_cost (hB : 2 ≤ B) (hd : d ≤ B) {R : ℝ} (hr : 1 ≤ R)
    (hr' : R ≤ (2:ℝ)^B) :
    R * ((1 + (d:ℝ) + ↑(2^B:ℕ))^24)^3 * (4*2^B) ≤ (2:ℝ)^(200*B) := by
  have hs : 1 + (d:ℝ) ≤ 2^B := by
    have h : d + 1 ≤ 2^B := by have := Nat.lt_two_pow_self (n := B); omega
    rw [add_comm]
    exact_mod_cast h
  have hmain : 1 + (d:ℝ) + ↑(2^B:ℕ) ≤ (2:ℝ)^(2*B) := by
    push_cast
    refine (add_le_add_left hs _).trans ?_
    rw [← mul_two,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hR : 0 < R := zero_lt_one.trans_le hr
  calc
    _ ≤ 2^B * (((2:ℝ)^(2*B))^24)^3 * (4*2^B) := by gcongr
    _ ≤ _ := by
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cover (hB : 2 ≤ B) (hd : d ≤ B) (G : Model d)
    (hG : G.PresentationHeight (2^B)) {R : ℝ} (hR : 1 ≤ R) (hR' : R ≤ (2:ℝ)^B) :
    ∃ (J : ℕ) (c : Fin J → Vec d), J ≤ 2^(200*B*B) ∧
      ∀ x : Vec d, ∃ j, R * G.dist x (c j) ≤ 1/(4*2^B) := by
  let N := 2^(200*B)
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
  let C : ℝ := (1 + (d:ℝ) + ↑(2^B:ℕ))^24
  have hC : G.Control C := Control.control_explicit d G (2^B) Nat.one_le_two_pow hG
  have hp : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ R * (C^3 * ‖grid v - y‖) :=
      mul_le_mul_of_nonneg_left (box_dist hC hbox hv) hp.le
    _ ≤ R * (C^3 * (1/(N:ℝ))) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      simpa only [N,C,Nat.cast_pow,Nat.cast_ofNat] using collection_cost hB hd hR hR'

#print axioms Fibre.Distance.mono
#print axioms cover

end Sampling
end Cyclic.Coord
end
