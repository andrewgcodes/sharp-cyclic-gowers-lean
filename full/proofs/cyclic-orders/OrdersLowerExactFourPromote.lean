import OrdersLowerExactFourRows

/-! Both edge labels obey the asymmetric test. The whole set of good
projections, before choosing any edge, is available for a third-slot
secant. In particular this test is uniform over the third argument. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false
variable {p m r n : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {Z : ZMod p → Vec m} {T : Tri m} {s₁ s₂ : ZMod p}
  {f : ZMod p → ℝ} {E : ZMod p × ZMod p → Prop}

lemma good_mass (hh : eps n ≤ pr E) : eps (n+1) ≤ pr (good n E) := by
  have he : pr (fun h : ZMod p × ZMod p => good n E h.2) = pr (good n E) := by
    rw [Cube.pr_pair (fun _ : ZMod p => good n E),Law.avg_const]
  rw [← he]
  exact (trim_mass hh).trans (Cube.pr_mono (fun _ h => h.2.2))

lemma width_lower (n : ℕ) :
    2*(12*(n+1))+1 ≤ width n ∧ 12*(n+1)+denBits n*2 ≤ width n ∧ 2 ≤ width n := by
  unfold width denBits kernelBits biasBits
  omega

def FullTrial (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (T : Tri m) (n z : ℕ) :=
  Trial γ χ T (2^width n) (eps (width n+z)) (eps (width n)) (2*eps z)

lemma edge_trial (hh : Packet n f γ χ Z T s₁ s₂ E) (hf : Glue.unit f)
    (hr : r ≤ n^2) {u : ZMod p} (hu : good n E u) (z : ℕ) :
    FullTrial γ χ T n z (edge Z s₂ u) := by
  intro l x hl hx
  exact (line_test hh hf hr hu z l x hl hx).mono
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    (by linarith only [eps_pos z])

theorem full_trial (hn : 2 ≤ n) (hh : Packet n f γ χ Z T s₁ s₂ E) (hf : Glue.unit f)
    (hr : r ≤ n^2) (z : ℕ) :
    ∀ v, smallActive γ χ (eps (width n)) v → FullTrial γ χ T n z v := by
  have hle := Nat.le_succ n
  have hmain := promote (PairProof.lift_up hh.lifts hle)
    (PairProof.stable_up hh.stable hle) hh.char (by omega) (good_mass hh.popular)
    (fun u hu => line_test hh hf hr hu z)
  intro v hv l x hl hx
  have ht := hmain v (small_mono hv (eps_le (width_lower n).1)) l x hl hx
  refine ht.mono ?_ le_rfl
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (width_lower n).2.1

#print axioms edge_trial
#print axioms full_trial
end Cyclic.Orders.NearFour.Exact.HallProof
end
