import OrdersLayersComm
import OrdersShortLie

/-! In the associated graded, products add and commutators are
Lie brackets. The proof uses centrality after a strict quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d i l : ℕ} {G : Model d} {x y z w : Vec d}

theorem comm_term (hx : G.level i x) (hy : G.level l y) :
    G.level (i+l+1) (G.log (G.comm x y) - extendC G.bracketQ (G.log x) (G.log y)) := by
  obtain ⟨e,H,_,_,π,hπ,hker⟩ := G.factor _ (G.layerQ_ideal (i+l+1))
  have hc (t : Vec e) : H.mul t (π.toFun (G.comm x y)) = H.mul (π.toFun (G.comm x y)) t := by
    obtain ⟨u,_,rfl⟩ := hπ.onto 1 t (H.level_one _)
    have hz := (hker _).mpr ((G.log_mem_layerQ _ _).mpr
      (G.level_comm (G.level_comm hx hy) (G.level_one u)))
    rw [π.comm,Model.comm] at hz
    exact ((H.inv_mul_cancel_right _ _).symm.trans
      ((congrArg (fun a => H.mul a _) hz).trans (H.zero_mul _))).symm
  rw [← G.mem_layerQ,← π.ker_logQ_eq hπ.cont hker,realSpace_ker,LinearMap.mem_ker,map_sub,
    π.logQ_map hπ.cont,π.map_extendC_log hπ.cont,sub_eq_zero,eq_comm]
  apply H.central_bracket
  · intro t; rw [H.exp_log]; exact hc t
  rw [H.exp_log,H.exp_log,π.comm]

def Lead (G : Model d) (i : ℕ) (x z : Vec d) : Prop :=
  G.level i x ∧ G.level (i+1) (G.log x - z)

namespace Lead

lemma exact_log (hx : G.level i x) : Lead G i x (G.log x) :=
  ⟨hx,by rw [sub_self]; exact G.level_zero _⟩

lemma value (h : Lead G i x z) : G.level i z := by
  intro b hb
  have he := h.2 b (by omega)
  rw [Pi.sub_apply,(G.log_level _ _).mpr h.1 b hb,zero_sub,neg_eq_zero] at he
  exact he

lemma add (hx : Lead G i x z) (hy : Lead G i y w) (hi : 1 ≤ i) :
    Lead G i (G.mul x y) (z+w) := by
  refine ⟨G.level_mul hx.1 hy.1,?_⟩
  intro b hb
  have hu := (G.log_level x i).mpr hx.1
  have hv := (G.log_level y i).mpr hy.1
  have he : G.logMul (G.log x) (G.log y) b = G.log x b + G.log y b :=
    sub_eq_zero.mp (G.cross_vanish (G.logMul_law b) hu hv (by omega))
  have h1 := hx.2 b hb
  have h2 := hy.2 b hb
  simp only [Pi.sub_apply,Pi.add_apply,G.log_mul,he] at h1 h2 ⊢
  linarith

lemma neg (hx : Lead G i x z) : Lead G i (G.inv x) (-z) := by
  refine ⟨G.level_inv hx.1,?_⟩
  intro b hb
  rw [G.log_inv,neg_sub_neg,← neg_sub,Pi.neg_apply,hx.2 b hb,neg_zero]

lemma remove (hx : Lead G i x (G.log y)) (hy : G.level i y) (hi : 1 ≤ i) :
    G.level (i+1) (G.mul (G.inv x) y) := by
  have h := (hx.neg.add (exact_log hy) hi).2
  rwa [neg_add_cancel,sub_zero,G.log_level] at h

lemma bracket (hx : Lead G i x z) (hy : Lead G l y w) :
    Lead G (i+l) (G.comm x y) (extendC G.bracketQ z w) := by
  refine ⟨G.level_comm hx.1 hy.1,?_⟩
  intro b hb
  have ht := comm_term hx.1 hy.1 b hb
  have hu := G.bracket_level hx.2 ((G.log_level y _).mpr hy.1) b (by omega)
  have hv := G.bracket_level hx.value hy.2 b (by omega)
  simp only [map_sub,LinearMap.sub_apply,Pi.sub_apply] at ht hu hv ⊢
  linarith

end Lead
#print axioms Lead.bracket
#print axioms Lead.remove
end Cyclic.Orders.Nil.Promote
end
