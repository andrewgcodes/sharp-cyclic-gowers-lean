import OrdersMetricLiftJoint

/-! Combine the errors using only one signed term per
axis. The admissible coefficients can still fill the full
range of each interval. -/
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
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}

section
lemma signed_error {E : Type} [NormedAddCommGroup E] {π : E →+ K} {z : Fin m → K}
    {L : ℝ} (hz : ∀ i, Close π L (z i)) (w : Fin m → ℤ) :
    Close π (m*L) (∑ i, (w i).sign • z i) := by
  unfold Close at hz
  choose v hv he using hz
  refine ⟨∑ i, (w i).sign • v i,?_,by simp only [map_sum,map_zsmul,he]⟩
  apply (norm_sum_le ..).trans
  have h (i : Fin m) (_ : i ∈ univ) : ‖(w i).sign • v i‖ ≤ L := by
    refine (norm_zsmul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hv i))
    rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact NearFour.Slope.WordRead.sign_le _
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

lemma Chart.signed {X : Surface j e B F U T}
    (Q : Chart X f ρ cover R b) (hr : 0 ≤ R)
    (x : ZMod p) (hx : Q.S x) (w : Fin B.m → ℤ) (hw : ∀ i, (w i).natAbs ≤ B.M i) :
    Close ρ (B.m*(11*R*2^b))
      (Q.D • f (∑ i, (w i).sign • values B X.s x i (w i).natAbs) -
        cover (∑ i, w i • (Q.c i + Q.L (Q.Z x) i))) := by
  have h := signed_error (fun i => Q.at_arg hr x hx i _ (hw i)) w
  rw [map_sum,map_sum,smul_sum,← sum_sub_distrib]
  convert h using 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul,smul_comm Q.D,smul_sub,← map_zsmul,NearFour.Slope.WordRead.sign_natAbs]

#print axioms Chart.signed
end

/-! Substitute the actual integer axis coefficients
only after applying the simultaneous slope estimate. The affine
map is used over the reals through its original linear part. -/
section
def form (B : AxisFamily n Y) (u : Fin B.m → V) (z : Vec B.s) :=
  ∑ i, (B.B z i) • u i

theorem Chart.difference {X : Surface j e B F U T}
    (Q : Chart X f ρ cover R b) (hr : 0 ≤ R) (hf : Carries f ρ U (e+7) R)
    (hn : 1 ≤ n) (x : ZMod p) (hx : Q.S x) (y z : ZMod p)
    (ho : (X.s x).own y = (X.s x).own z) (ht : B.tag y = B.tag z) :
    Close ρ (Q.D*R + B.m*(11*R*2^b))
      ((Q.D*B.D) • f (F x y-F x z) - cover (form B (Q.c + Q.L (Q.Z x)) (B.Z y-B.Z z))) := by
  obtain ⟨h₀,h₁⟩ := X.eligible (Q.active x hx)
  obtain ⟨w,hw,he,hv⟩ := h₀.represent hn h₁ y z ho ht
  have hu := (hf _ (hv.mono (by omega))).nsmul Q.D
  rw [X.f,map_sub,map_nsmul,smul_sub,← mul_smul] at hu
  have hh := hu.add (Q.signed hr x hx w hw)
  unfold values at hh
  rw [sub_add_sub_cancel] at hh
  have hform : form B (Q.c+Q.L (Q.Z x)) (B.Z y-B.Z z) =
      ∑ i, w i • (Q.c i + Q.L (Q.Z x) i) := by
    unfold form
    exact sum_congr rfl fun i _ => by rw [← he,Int.cast_smul_eq_zsmul];rfl
  rw [hform]
  exact hh

#print axioms Chart.difference
end

end Cyclic.Orders.Joint.MetricWord
end
