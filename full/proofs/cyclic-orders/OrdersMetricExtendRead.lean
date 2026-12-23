import OrdersMetricExtendErrors

/-! A single lifted equality contains both required
identities. The last coordinates give integer congruences,
while the first coordinates give an error in the original
space alone. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour.Anchor (Z realZ realZ_bound read read_apply)
variable {π : Vec r →+ G} {P : Fin d → G}

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {f : V →+ G}

theorem readout (P : Fin d → G) (hf : Function.Surjective f) :
    ∃ A : Vec d →ₗ[ℝ] V, ∀ w : Z d, f (A (realZ w)) = read P w := by
  choose u hu using fun i => hf (P i)
  refine ⟨Fintype.linearCombination ℝ u,?_⟩
  intro w
  rw [Fintype.linearCombination_apply,map_sum,read_apply]
  exact sum_congr rfl fun i _ => by
    change f ((w i:ℝ) • u i) = _
    rw [Int.cast_smul_eq_zsmul,map_zsmul,hu]

theorem extract {x : G} {L : ℝ} {y : V × Vec d} {A : Vec d →ₗ[ℝ] V}
    (ha : ∀ w : Z d, f (A (realZ w)) = read P w)
    (h : Close (step π P) L (includeValue P x - liftCover P f y)) :
    ∃ w : Vec d, ‖w‖ ≤ L ∧ (∀ i, ∃ n : ℤ, w i + y.2 i = n) ∧
      Close π L (x - f (y.1 + A y.2 + A w)) := by
  obtain ⟨⟨z,w⟩,hb,he⟩ := h
  rw [Prod.norm_def,max_le_iff] at hb
  rw [eq_sub_iff_add_eq] at he
  change project P (π z,w) + project P (f y.1,y.2) = project P (x,0) at he
  rw [← map_add] at he
  obtain ⟨n,hn,hu⟩ := (same (P:=P) (x:=x) (y:=π z + f y.1)
    (v:=0) (w:=w + y.2)).mp he.symm
  rw [sub_zero] at hu
  refine ⟨w,hb.2,fun i => ⟨n i,congrFun hu.symm i⟩,z,hb.1,?_⟩
  have hh := ha n
  rw [hu,map_add,map_add,hn] at hh
  rw [map_add,map_add,add_assoc (f y.1),add_comm (f (A y.2)),hh]
  abel

#print axioms readout
#print axioms extract
end

end Cyclic.Orders.Joint.MetricWord
end
