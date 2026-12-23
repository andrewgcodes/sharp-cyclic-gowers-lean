import OrdersControlTail
import OrdersShortDecorrelation

/-! A normalized displacement must fit into its own derivative space.
The two exceptional probabilities together are strictly smaller than
the lower bound from the fourth moment. -/
noncomputable section
namespace Cyclic.Orders.Geometric
open Finset Module
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [Nonempty Ω] [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] {m R K b C₀ n L R₀ : ℕ} {α A : ℝ}
  {ν : Law Ω} {X : Fin m → Ω → H} {q : H → V} {Z : Fin m → H → WhiteSpace R}

def gap (α : ℝ) := 1 - (α⁻¹-1)
def chance (α : ℝ) (K : ℕ) := (gap α)^2 / (64*K)

lemma gap_pos (ha : 1/2 < α) : 0 < gap α := by
  have h : 0 < α := by linarith
  have hi : α⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ h).mpr (by linarith)
  unfold gap
  linarith

lemma chance_pos (ha : 1/2 < α) (hk : 1 ≤ K) : 0 < chance α K := by
  have := gap_pos ha
  unfold chance
  positivity

def Bounds (ν : Law Ω) (X : Fin m → Ω → H) (Z : Fin m → H → WhiteSpace R) (K b : ℕ) :=
  ∀ v : WhiteSpace R, ‖v‖ = 1 → ∀ i,
    (∀ t : ℝ, 0 ≤ t → ν.probability (fun ω =>
      (K:ℝ)*(1+t)^b < |⟪v,Z i (X i ω)⟫|) ≤ Real.exp (-t)) ∧
    ν.avg (fun ω => ⟪v,Z i (X i ω)⟫^4) ≤ (K:ℝ)

omit [Nonempty Ω] in
theorem large_chord (hm : 2 ≤ m) (ha : 1/2 < α) (hb : α < 1) (hk : 1 ≤ K)
    (hr : 0 < R) (hc : Contract ν X α) (hw : White ν X q Z) (hz : Bounds ν X Z K b) :
    ∃ i j : Fin m, i ≠ j ∧ chance α K ≤ ν.probability (fun ω =>
      gap α * R / 2 ≤ ‖Z j (X j ω)-Z i (X i ω)‖^2) := by
  obtain ⟨i,j,hij,hi⟩ := large_trace ν hm (fun a ω => Z a (X a ω)) hw.trace
  have hd := gap_pos ha
  refine ⟨i,j,hij,displacement ν (R := R) (K := K) (by positivity) (by positivity) hd
    (fun ω => ‖Z j (X j ω)-Z i (X i ω)‖) ?_ ?_⟩
  · apply diff_second ν (fun ω => Z i (X i ω)) (fun ω => Z j (X j ω)) hd hi
    exact fun v => hc.decorrelate ha hb hij (fun x => ⟪v,Z i x⟫) (fun x => ⟪v,Z j x⟫)
      (hw.mean i v) (hw.mean j v)
  exact diff_fourth ν (fun ω => Z i (X i ω)) (fun ω => Z j (X j ω))
    (fun v hv => (hz v hv i).2) (fun v hv => (hz v hv j).2)

theorem rank_inequality (hm : 2 ≤ m) (ha : 1/2 < α) (hb : α < 1) (hk : 1 ≤ K)
    (hA : 0 < A) (hn : 2 ≤ n) (hl : L ≤ 2^(C₀*n)) (hr : R₀ ≤ C₀*n^C₀)
    (hkl : (ν.KL (Law.unif Ω)+1)/(A*n) ≤ chance α K / 4)
    (hu : ∀ i j, i ≠ j → (Law.unif Ω).map (fun ω => (X i ω,X j ω-X i ω)) = Law.unif (H × H))
    (hc : Contract ν X α) (hw : White ν X q Z) (hz : Bounds ν X Z K b)
    {B : H → H → Prop} (hd : DiffList q B L R₀)
    (hB : ∀ ω, 0 < ν.mass ω → ∀ i j, i ≠ j → B (X j ω-X i ω) (X i ω)) :
    gap α * R / 2 ≤ ((R₀:ℝ)+1)*(2*((K:ℝ)*(1+(A+3*C₀)*n)^b))^2 := by
  by_cases hR : R = 0
  · rw [hR,Nat.cast_zero,mul_zero,zero_div]
    positivity
  obtain ⟨i,j,hij,hchord⟩ := large_chord hm ha hb hk (Nat.pos_of_ne_zero hR) hc hw hz
  choose W hw' hW using hw.diff hd i j
  have hp : 0 ≤ (A+3*C₀)*n := by positivity
  refine chord_witness hA hn hl hr (chance_pos ha hk) hkl
    (hu i j hij) (hu j i hij.symm) (Z i) (Z j)
    (fun v hv => (hz v hv i).1 _ hp) (fun v hv => (hz v hv j).1 _ hp)
    hchord W hw' ?_
  intro ω hω
  simpa only [add_sub_cancel] using hW _ _ (hB ω hω i j hij)

#print axioms large_chord
#print axioms rank_inequality
end Cyclic.Orders.Geometric
