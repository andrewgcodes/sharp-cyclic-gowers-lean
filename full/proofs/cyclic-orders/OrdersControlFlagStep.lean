import OrdersControlFlagSupport

/-! At a fixed block size, small distance yields a controlled raw
displacement and an integral right translation. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

open Quant (Coeff Whole read)
open scoped ContDiff

abbrev base (r : ℕ) := flat r r
abbrev dim (r : ℕ) := Quant.dim (base r)
abbrev M (r : ℕ) := Quant.group (base r)
abbrev RawVec (r : ℕ) := Vec (dim r)

def point (x : Vec r) (a : Coeff (base r)) : RawVec r :=
  (Quant.raw (base r)).decode (Quant.pack (base r) x a)

/-- A certificate for the raw displacement and its evaluation law. -/
def Close (δ : ℝ) (x y : Vec r) (a b : Coeff (base r)) :=
  ∃ (u : Vec r) (w : Coeff (base r)), ‖u‖ ≤ δ ∧ (∀ i, |w i| ≤ δ) ∧
    integral (u+x-y) ∧ ∀ t, integral (t+y) →
      ∃ n : ℤ, read (base r) b t + n = read (base r) w t + read (base r) a (t+u)

lemma raw_close (G : Raw d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y {δ : ℝ}, G.model.dist (G.decode x) (G.decode y) ≤ δ →
      K*δ < 1 → ∃ u z, ‖u‖ ≤ K*δ ∧ integral z ∧ G.mul y z = G.mul u x := by
  obtain ⟨C,hC⟩ := G.model.stepBound_exists
  obtain ⟨L,hL⟩ := G.encode_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec d) 1) (isCompact_closedBall _ _)
  refine ⟨C + L*C,le_trans hC.one (le_add_of_nonneg_right
    (mul_nonneg L.coe_nonneg hC.pos.le)),fun x y δ hd hs => ?_⟩
  have hp := (G.model.dist_nonneg _ _).trans hd
  rw [add_mul] at hs
  have hle := mul_le_mul_of_nonneg_left hd hC.pos.le
  obtain ⟨u,hu,hb⟩ := hC.displacement (hle.trans_lt
    ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg L.coe_nonneg hC.pos.le) hp)).trans_lt hs))
  obtain ⟨z,hz,hz'⟩ := Model.equiv_iff.mp hu.symm
  refine ⟨G.encode u,G.encode z,?_,G.encode_integral hz,?_⟩
  · have hn := hL.dist_le_mul u
      (by rw [Metric.mem_closedBall,dist_zero_right];exact hb.trans (by
          have := mul_nonneg (mul_nonneg L.coe_nonneg hC.pos.le) hp;linarith))
      0 (by simp)
    rw [G.encode_zero,dist_zero_right,dist_zero_right] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left (hb.trans hle) L.coe_nonneg).trans (by
      rw [add_mul,← mul_assoc]
      exact le_add_of_nonneg_left (mul_nonneg hC.pos.le hp)))
  simpa only [G.encode_mul,G.encode_decode] using congrArg G.encode hz'

lemma of_raw {δ : ℝ} {a b : Coeff (base r)} (ha : Quant.Small (base r) a)
    (hb : Quant.Small (base r) b) {x y : Vec r} {u z : RawVec r}
    (hu : ‖u‖ ≤ δ) (hz : integral z)
    (he : Quant.op (base r) (Quant.pack (base r) y b) z =
      Quant.op (base r) u (Quant.pack (base r) x a)) :
    Close δ x y a b := by
  let G := base r
  have h₁ := congrArg (Quant.base (base r)) he
  simp only [Quant.base_op,Quant.base_pack] at h₁
  change y + Quant.base G z = Quant.base G u + x at h₁
  have h₂ := congrArg (Quant.coeff (base r)) he
  simp only [Quant.coeff_op,Quant.base_pack,Quant.coeff_pack _ _ ha,
    Quant.coeff_pack _ _ hb] at h₂
  refine ⟨Quant.base G u,Quant.coeff G u,(Quant.base_norm G _).trans hu,
    fun i => (Quant.coeff_bound G _ i).trans hu,?_,fun t ht => ?_⟩
  · rw [← h₁,add_sub_cancel_left]
    exact Quant.base_integral G hz
  obtain ⟨n,hn⟩ := Quant.read_whole G (Quant.coeff_whole G hz) ht
  refine ⟨n,?_⟩
  have hh := congrArg (fun c => read (base r) c t) h₂
  simp only [Quant.read_add,Quant.read_act] at hh
  rw [← hn]
  exact hh

def StepControl (r : ℕ) (K : ℝ) :=
  ∀ {δ : ℝ} {x y : Vec r} {a b : Coeff (base r)},
    Quant.Small (base r) a → Quant.Small (base r) b →
    (M r).dist (point x a) (point y b) ≤ δ → K*δ < 1 → Close (K*δ) x y a b

lemma control (r : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ StepControl r K := by
  obtain ⟨K,hK,h⟩ := raw_close (Quant.raw (base r))
  refine ⟨K,hK,?_⟩
  intro δ x y a b ha hb hd hs
  obtain ⟨u,z,hu,hz,he⟩ := h _ _ hd hs
  exact of_raw ha hb hu hz he

#print axioms control
end Mask
end Cyclic.Orders.Flag
end
