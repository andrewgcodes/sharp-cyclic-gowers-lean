import OrdersMetricLiftDivide
import OrdersGowersExactFourSupport

/-! Pack the two real components into a single
coordinate list. Scaling by the axis lengths is exact on
both components, including zero-dimensional factors. -/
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
open NearFour.Slope (Quad alt4)
variable {K : Type} [AddCommGroup K] {q : ℕ} {ρ : Vec r × Vec d →+ K}
  {N : Fin m → ℕ} {R : ℝ}

section
def unpack (r d : ℕ) : Vec (r+d) →+ Vec r × Vec d :=
  AddMonoidHom.mk' (fun v => (fun i => v (i.castAdd d),fun j => v (j.natAdd r)))
    (fun _ _ => rfl)

lemma unpack_bound (x : Vec (r+d)) : ‖unpack r d x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm x (i.castAdd d)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    norm_le_pi_norm x (j.natAdd r)

def flatten (ρ : Vec r × Vec d →+ K) : Vec (r+d) →+ K := ρ.comp (unpack r d)

lemma flat_close {x : K} : Close (flatten ρ) R x ↔ Close ρ R x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(unpack_bound y).trans hy,rfl⟩
  rintro ⟨⟨u,v⟩,h,rfl⟩
  rw [Prod.norm_def] at h
  refine ⟨Fin.append u v,(NearFour.Exact.Test.app_norm ..).trans h,?_⟩
  change ρ (unpack r d (Fin.append u v)) = _
  apply congrArg ρ
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Fin.append_left ..
  exact Fin.append_right ..

lemma entrywise {y : Fin m → K} (hn : ∀ i, 1 ≤ N i) (hR : 0 ≤ R) :
    Close (Scale.bundle (flatten ρ) N) R y ↔ ∀ i, Close ρ (R/N i) (y i) := by
  rw [Scale.entries hn hR]
  exact forall_congr' fun _ => flat_close

#print axioms entrywise
end

/-! All slopes satisfy one scaled quadruple bound
at the same time. Longer axes require smaller errors in
their unit slopes. -/
section
variable [NeZero p] {Y : ZMod p → Vec s} {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K}

theorem Surface.linearize (X : Surface j e B F U T) (hn : 1 ≤ n)
    (hr : 0 < R) (h : Rectify.Long ρ (32*R)) (hf : Carries f ρ U (e+7) R) :
    ∃ A : ZMod p → Fin B.m → K, (∀ x, X.domain x → ∀ i t, t ≤ B.M i →
      Close ρ (R+R) (f (values B X.s x i t) - t • A x i)) ∧
      eps (4*n) ≤ pr (Scale.NearQuad (Scale.bundle (flatten ρ) B.M) (9*R) X.domain A) := by
  obtain ⟨A,hA⟩ := X.slopes hn h (by linarith) hf
  refine ⟨A,hA,X.quads.trans (pr_mono ?_)⟩
  intro q hq
  exact ⟨hq.1,(entrywise B.pos (by positivity)).mpr
    (fun i => divide X h (by linarith) hf hA hq.1 hq.2 i)⟩

#print axioms Surface.linearize
end

end Cyclic.Orders.Joint.MetricWord
end
