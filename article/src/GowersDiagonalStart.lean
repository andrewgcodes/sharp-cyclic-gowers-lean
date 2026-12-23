import GowersDirection
import GowersShift

/-! Removing the Hamming-weight classes along the diagonal by differencing. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {p : ℕ} [NeZero p]

def slope [Fact (Nat.Prime p)] (i : Fin d) : ZMod p :=
  -((↑(i.val+1) : ZMod p)⁻¹)

def along (c : ZMod p) : ZMod p →+ ZMod p × ZMod p where
  toFun t := (t, c*t)
  map_zero' := by simp
  map_add' t u := by simp [mul_add]

def layer (a : Fin d → ZMod p) (f : ZMod p → ℝ) (k : ℕ) (z : ZMod p × ZMod p) : ℝ :=
  ∏ w : Finset (Fin d) with w.card = k, f (vertex a (z.1 + k*z.2) w)

omit [NeZero p] in
theorem layer_bound (a : Fin d → ZMod p) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (k : ℕ) (z : ZMod p × ZMod p) : |layer a f k z| ≤ 1 := by
  rw [layer, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _

omit [NeZero p] in
theorem layer_zero (a : Fin d → ZMod p) (f : ZMod p → ℝ) (z : ZMod p × ZMod p) :
    layer a f 0 z = f z.1 := by
  have he : (univ.filter fun w : Finset (Fin d) => w.card = 0) = {∅} := by ext; simp
  rw [layer, he, prod_singleton]
  simp

omit [NeZero p] in
theorem layer_prod (a : Fin d → ZMod p) (f : ZMod p → ℝ) (z : ZMod p × ZMod p) :
    (∏ w, f (vertex (fun i => a i + z.2) z.1 w)) =
    f z.1 * ∏ i : Fin d, layer a f (i.val+1) z := by
  have hw (w : Finset (Fin d)) (_ : w ∈ univ) : w.card ∈ range (d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ w))
  have hs (w : Finset (Fin d)) : vertex (fun i => a i + z.2) z.1 w =
      vertex a (z.1 + w.card*z.2) w := by
    simp only [vertex, sum_add_distrib, sum_const, nsmul_eq_mul]
    abel
  calc
    _ = ∏ k ∈ range (d+1), layer a f k z := by
      rw [← prod_fiberwise_of_maps_to (g := Finset.card) hw]
      refine prod_congr rfl fun k _ => prod_congr rfl fun w h => ?_
      rw [hs, (mem_filter.mp h).2]
    _ = _ := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => layer a f k z), Fin.prod_univ_succ]
      rw [Fin.val_zero, layer_zero]
      rfl

omit [NeZero p] in
theorem index_ne (hp : d < p) (i : Fin d) : (↑(i.val+1) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

omit [NeZero p] in
theorem slope_ne [Fact (Nat.Prime p)] (hp : d < p) (i : Fin d) :
    slope i ≠ (0 : ZMod p) := neg_ne_zero.mpr (inv_ne_zero (index_ne hp i))

omit [NeZero p] in
theorem layer_invariant [Fact (Nat.Prime p)] (hp : d < p) (a : Fin d → ZMod p)
    (f : ZMod p → ℝ) (i : Fin d) (z : ZMod p × ZMod p) (u : ZMod p) :
    layer a f (i.val+1) (z + along (slope i) u) = layer a f (i.val+1) z := by
  have h : (z + along (slope i) u).1 + ↑(i.val+1) * (z + along (slope i) u).2 =
      z.1 + ↑(i.val+1)*z.2 := by
    change z.1 + u + (↑(i.val+1) : ZMod p) * (z.2 + slope i * u) = _
    rw [mul_add, ← mul_assoc, slope, mul_neg, mul_inv_cancel₀ (index_ne hp i)]
    ring
  unfold layer
  rw [h]

theorem joint_nonneg (hd : 0 < d) (c : Fin d → ZMod p) (f g : ZMod p → ℝ) :
    0 ≤ joint c f g := by
  rw [joint_sections ⟨0,hd⟩]
  exact expect_nonneg fun _ _ => sectionPair_nonneg _ _ _ _ _

omit [NeZero p] in
theorem along_cube (c : Fin d → ZMod p) (f g : ZMod p → ℝ) (h : Fin d → ZMod p)
    (z : ZMod p × ZMod p) :
    cube (fun _ y => (↑(f y.1 * g y.2) : ℂ)) (fun i => along (c i) (h i)) z =
    ↑((∏ w, f (vertex h z.1 w)) * ∏ w, g (vertex (fun i => c i * h i) z.2 w)) := by
  rw [cube_real, ← prod_mul_distrib]
  apply congrArg (fun t : ℝ => (t : ℂ))
  refine prod_congr rfl fun w _ => ?_
  simp [vertex, Prod.fst_sum, Prod.snd_sum, along]

theorem along_mean (c : Fin d → ZMod p) (f g : ZMod p → ℝ) :
    (𝔼 h : Fin d → ZMod p, 𝔼 z : ZMod p × ZMod p,
      cube (fun _ y => (↑(f y.1 * g y.2) : ℂ)) (fun i => along (c i) (h i)) z) =
    ↑(joint c f g) := by
  simp only [expect_prod, along_cube, joint, S, Fintype.expect_mul_expect, Complex.ofReal_expect]

def diagonal (a : Fin d → ZMod p) (B : (Fin d → ZMod p) → ℝ) (t : ZMod p) :=
  B (fun i => a i + t)

theorem diagonal_start [Fact (Nat.Prime p)] (hd : 0 < d) (hp : d < p)
    {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (B : (Fin d → ZMod p) → ℝ)
    (a : Fin d → ZMod p) :
    |𝔼 t, S f (fun i => a i + t) * diagonal a B t| ^ (2^d) ≤
      joint (d := d) slope f (diagonal a B) := by
  let F := fun z : ZMod p × ZMod p => (↑(f z.1 * diagonal a B z.2) : ℂ)
  let G := fun (i : Fin d) (z : ZMod p × ZMod p) => (↑(layer a f (i.val+1) z) : ℂ)
  have h := directions (fun i => along (slope i)) F G
    (fun i z => by unfold G; rw [Complex.norm_real, Real.norm_eq_abs]; exact layer_bound a hf _ _)
    (fun i z t => by unfold G; rw [layer_invariant hp])
  have he : (𝔼 z, F z * ∏ i, G i z) =
      ↑(𝔼 t, S f (fun i => a i + t) * diagonal a B t) := by
    rw [expect_prod, expect_comm, Complex.ofReal_expect]
    refine expect_congr rfl fun t _ => ?_
    rw [S, expect_mul, Complex.ofReal_expect]
    refine expect_congr rfl fun x _ => ?_
    unfold F G
    rw [layer_prod a f (x,t), ← Complex.ofReal_prod, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  unfold F at h
  rw [along_mean, Complex.norm_real, Real.norm_of_nonneg (joint_nonneg hd _ _ _)] at h
  exact h

theorem diagonal_select [Fact (Nat.Prime p)] (hd : 0 < d) (hp : d < p)
    {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) {B : (Fin d → ZMod p) → ℝ}
    {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ 𝔼 h, S f h * B h) :
    ∃ a, η ^ (2^d) ≤ joint (d := d) slope f (diagonal a B) := by
  have hm : η ≤ 𝔼 a : Fin d → ZMod p, 𝔼 t, S f (fun i => a i + t) * diagonal a B t := by
    rw [expect_comm]
    apply le_expect univ_nonempty
    intro t _
    apply le_trans hc
    apply le_of_eq
    symm
    exact Fintype.expect_equiv (Equiv.addRight (fun _ : Fin d => t)) _ _ (fun _ => rfl)
  obtain ⟨a,_,ha⟩ := exists_le_of_le_expect univ_nonempty hm
  exact ⟨a,(pow_le_pow_left₀ hη (ha.trans (le_abs_self _)) _).trans (diagonal_start hd hp hf B a)⟩

#print axioms diagonal_select
end Cyclic.Gowers
