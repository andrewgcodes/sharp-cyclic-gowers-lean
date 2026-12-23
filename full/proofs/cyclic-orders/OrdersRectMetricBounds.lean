import OrdersCoefficientsDefs
import OrdersRectInput
import NetworkRankLift

/-! Metric boxes on the outputs, short coordinates on the inputs.
L bounds bits, rank and allowed cost amplification only. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Denom.Exact Coefficients Ordered Short Finset
open scoped Classical
set_option autoImplicit false

abbrev Q (d : ℕ) := Fin d → ℚ

variable {V : Type} [AddCommGroup V] {d k L L' t : ℕ} {C : Balls V} {P : Fin k → V}
  {x y : V}

def Near (C : Balls V) (t L : ℕ) (P : Fin k → V) (x : V) :=
  Thick C (L*t) (RBox L P) x

lemma Near.of_thick (hL : 1 ≤ L) (h : Thick C t (RBox L P) x) : Near C t L P x :=
  h.mono (Nat.le_mul_of_pos_left _ hL) fun _ h => h

lemma Near.mono (h : Near C t L P x) (hle : L ≤ L') : Near C t L' P x :=
  Thick.mono h (Nat.mul_le_mul_right _ hle) (fun _ h => h.mono hle)

lemma Near.neg (h : Near C t L P x) : Near C t L P (-x) := thick_neg h

lemma Near.add (hx : Near C t L P x) (hy : Near C t L' P y) :
    Near C t (L+L'+1) P (x+y) := by
  have h := thick_add hx hy
  rw [← add_mul] at h
  exact h.mono (Nat.mul_le_mul_right _ (by omega)) (fun _ a => a)

lemma Near.sub (hx : Near C t L P x) (hy : Near C t L' P y) :
    Near C t (L+L'+1) P (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Near.left (h : Near C t L P x) (R : Fin d → V) : Near C t L (Fin.append P R) x :=
  Thick.mono h le_rfl fun _ hx => hx.left _

lemma Near.right (h : Near C t L P x) (R : Fin d → V) : Near C t L (Fin.append R P) x :=
  thick_right R h

lemma small_sub {x y : Q d} (hx : SmallVec (2^L) x) (hy : SmallVec (2^L') y) :
    SmallVec (2^(L+L'+1)) (x-y) := by
  open Network.RankBound in
    exact (standard _).mp (show RBox (L+L'+1) (std d) (x-y) from by
      rw [sub_eq_add_neg]
      exact RBox.add ((standard _).mpr hx) (RBox.neg ((standard _).mpr hy)))

variable [Module ℚ V]

lemma Near.combo (hC : Lift.Stable C) (hL : 2 ≤ L) (hd : d ≤ L) {c : Q d}
    (hc : SmallVec (2^L) c) {f : Fin d → V} (hf : ∀ i, Near C t L P (f i)) :
    Near C t (L^5) P (∑ i, c i • f i) := by
  unfold Near Thick at hf
  choose g hg he using hf
  refine ⟨∑ i, c i • g i,box_combo_bits hL hd hc hg,?_⟩
  rw [←sum_sub_distrib]
  have hb := Lift.sum_near C (fun i => c i • f i - c i • g i)
    (fun i => by rw [←smul_sub]; exact hC _ (he i)) univ
  rw [card_univ,Fintype.card_fin,←mul_assoc] at hb
  apply C.mono (Nat.mul_le_mul_right t ?_) hb
  exact (Nat.mul_le_mul_right _ hd).trans ((sq L).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

lemma Near.eval (hC : Lift.Stable C) (hL : 2 ≤ L) (hd : d ≤ L)
    (M : Q d →ₗ[ℚ] V) (hm : ∀ i, Near C t L P (M (Pi.single i 1)))
    {v : Q d} (hv : SmallVec (2^L) v) : Near C t (L^5) P (M v) := by
  have he : ∑ i, v i • M (Pi.single i 1) = M v := by
    simp only [← map_smul,← map_sum,← Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
  rw [← he]
  exact Near.combo hC hL hd hv hm

#print axioms Near.eval
end Cyclic.Orders.Rect.Metric
end
