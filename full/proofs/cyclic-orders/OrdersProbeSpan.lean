import OrdersProbeImage

/-! Compress an entire family of relation images to the
evaluations of at most one clock per generator. Large field
multipliers change the arguments, never the error radii. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Module Denom.Exact
variable {d : ℕ} {X : Type}

def values (P : Fin d → ZMod p →+ Space U W) : (Fin d → ZMod p) →+ Space U W :=
  AddMonoidHom.mk' (fun a => ∑ i, P i (a i)) (by
    intro a b
    simp only [Pi.add_apply,map_add,sum_add_distrib])

lemma values_smul (P : Fin d → ZMod p →+ Space U W) (v : Fin d → ZMod p) (a : ZMod p) :
    values P (a • v) = Drift.linear P v a := by
  change (∑ i, P i (a*v i)) = ∑ i, P i (v i*a)
  exact sum_congr rfl fun i _ => by rw [mul_comm]

lemma box_linear {P : Fin d → ZMod p →+ Space U W} {Q : ZMod p →+ Space U W}
    (h : IBox n P Q) : ∃ v, Q = Drift.linear P v := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨fun i => (z i:ZMod p),?_⟩
  apply AddMonoidHom.ext
  intro a
  rw [Denom.Exact.ev,AddMonoidHom.finsetSum_apply]
  change (∑ i, z i • P i a) = ∑ i, P i ((z i:ZMod p)*a)
  exact sum_congr rfl fun i _ => by rw [← zsmul_eq_mul,map_zsmul]

lemma combinations {K : Type} [Field K] (v : X → Fin d → K) :
    ∃ m ≤ d, ∃ f : Fin m → X, ∀ x, ∃ a : Fin m → K, v x = ∑ j, a j • v (f j) := by
  obtain ⟨ι,b,_,he,hi⟩ := exists_linearIndependent' K v
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have hc : Fintype.card ι ≤ d := by simpa using hi.fintype_card_le_finrank
  refine ⟨_,hc,b ∘ e,fun x => ?_⟩
  have hh : v x ∈ Submodule.span K (Set.range (v ∘ b)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hh
  exact ⟨a ∘ e,ha.symm.trans (e.sum_comp (fun i => a i • v (b i))).symm⟩

theorem basis (P : Fin d → ZMod p →+ Space U W)
    (Q : X → ZMod p →+ Space U W) (h : ∀ x, ∃ v, Q x = Drift.linear P v) :
    ∃ m ≤ d, ∃ f : Fin m → X,
    ∀ {J : Type} [Fintype J] (g : J → X) (a : J → ZMod p), ∃ b : Fin m → ZMod p,
      ∑ j, Q (g j) (a j) = ∑ i, Q (f i) (b i) := by
  choose v hv using h
  obtain ⟨m,hm,f,hf⟩ := combinations v
  choose z hz using hf
  refine ⟨m,hm,f,?_⟩
  intro J _ g a
  refine ⟨fun i => ∑ j, a j*z (g j) i,?_⟩
  have he (x t) : Q x t = ∑ i, Q (f i) (t*z x i) := by
    simp_rw [hv,← values_smul]
    rw [hz x,smul_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul]
  conv_lhs => arg 2; ext j; rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (map_sum (Q (f i)) _ _).symm

#print axioms basis
end Cyclic.Orders.Joint.Probe
end
