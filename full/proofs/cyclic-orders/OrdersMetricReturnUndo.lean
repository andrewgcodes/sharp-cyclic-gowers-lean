import OrdersMetricReturnClear
import OrdersUnitsNearFourReadForms

/-! Read the real coordinate and every integer
residue from the same lifted vector. Periods are restored
only on the full expression. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Extension Source)
open Response (Point)
open Response.Refine (Chosen)
variable {J K B D v u : ℕ}
open Response.TripleSlope (companion)
open NearFour.Metric (Close)
open NearFour.Slope (Quad alt4)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {π : Vec r →+ G} {g : V →+ G}
    {i : Fin 3} {f : ZMod p → ZMod p → G} {E E' : Point (ZMod p) → Prop}
open NearFour.ShortGrid (Coeff)
open Scale (bundle evaluate)
open NearFour.Slope (Y read)
open Drift (Space project real step)
variable {W : Submodule ℝ (Vec r)} {U : Vec r}
open Response.TripleSlope (entry)
variable {X : ZMod p → Vec d} {h : ℕ} {sl : ScaledPair.Pair p → Coeff d →+ G}

section
theorem bound_read {x : Y r} {R : ℝ} {H : ℝ}
    (hg : NearFour.Slope.Gap U W R)
    (h : Close (Drift.step U W) H (Drift.project U W x)) :
    ∃ v : Vec r, ‖v‖ ≤ H+r*R ∧ read U v = x.1 ∧ Coord.integral (v - x.2) :=
  ((Drift.close_iff x).mp h).represent hg

lemma group_sum {ι : Type} [Fintype ι] (s : Finset ι) {H : ℝ}
    {f : ι → G} (h : ∀ i, Close π H (f i)) :
    Close π (s.card*H) (∑ i ∈ s, f i) := by
  unfold Close at h
  choose y hy he using h
  refine ⟨∑ i ∈ s, y i,?_,by simp only [map_sum,he]⟩
  refine (norm_sum_le ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=s) (fun i _ => hy i)

#print axioms bound_read
#print axioms group_sum
end

/-! Clear the three slope denominators, sum all
scaled slope errors and then remove the period quotient.
The coarse integer word remains an exact real summand. -/
section
theorem undo {n M : ℕ} {R H L : ℝ} {a : Y r} {z : ℝ} {b : Fin 3 → Space U W}
    {Z : Fin 3 → Y r} (hg : NearFour.Slope.Gap U W L)
    (ha : Close (Drift.step U W) H (n • Drift.project U W a - (∑ i, b i) - Drift.real U W z))
    (hb : ∀ i, Close (Drift.step U W) R (M • b i - Drift.project U W (Z i))) :
    ∃ w : Vec r, ‖w‖ ≤ M*H+3*R+r*L ∧
      read U w = (M*n) • a.1 - (∑ i, (Z i).1) - M • z ∧
      Coord.integral (w - ((M*n) • a.2 - ∑ i, (Z i).2)) := by
  have ht := group_sum univ hb
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,sum_sub_distrib,← smul_sum,← map_sum] at ht
  have he := (ha.nsmul M).add ht
  let y : Y r := (M*n) • a - (∑ i, Z i) - M • (z,(0:Vec r))
  have hh : Close (Drift.step U W) (M*H+3*R) (Drift.project U W y) := by
    change Close _ _ (M • (n • Drift.project U W a - ∑ i, b i - Drift.project U W (z,0)) +
      (M • (∑ i, b i) - Drift.project U W (∑ i, Z i))) at he
    have sm (x y : Space U W) : M • (x-y) = M • x - M • y := by
      exact smul_sub M x y
    rw [sm,sm] at he
    simp only [y,map_sub,map_nsmul,mul_smul]
    convert he using 1
    abel
  obtain ⟨w,hw,hr,hz⟩ := bound_read hg hh
  refine ⟨w,hw,?_,?_⟩
  · simpa only [y,Prod.fst_sub,Prod.smul_fst,Prod.fst_sum] using hr
  simpa only [y,Prod.snd_sub,Prod.smul_snd,Prod.snd_sum,smul_zero,sub_zero] using hz

#print axioms undo
end

end Cyclic.Orders.Joint.MetricWord
end
