import OrdersGowersHaarReflection
import OrdersPartnersConditionalDefs

/-! The dual integrand on a cube omits the base and reverses conjugation.
Its conditional average over the base vertex defines the dual readout. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


def diagonal (a : ℕ) (v : Vec d) (x : Vertex a → G.Space) :=
  fun w => G.leftAction v (x w)

lemma diagonal_preserving (a : ℕ) (v : Vec d) :
    MeasurePreserving (G.diagonal a v) (G.haarCubes a) (G.haarCubes a) :=
  G.haarCubes_invariant a (Cube.const G v)

lemma vertex_lifts (a : ℕ) (w : Vertex a) :
    Lifts G (G.haarCubes a) (fun x => x w) := by
  refine ⟨continuous_apply w,G.marginal a w,G.diagonal a,?_,?_,G.diagonal_preserving a,
    fun _ _ => rfl⟩
  · apply continuous_pi
    intro v
    exact G.continuous_action.comp (continuous_fst.prodMk ((continuous_apply v).comp continuous_snd))
  · intro x
    exact funext fun v => G.shift_zero _

def dualFn (a : ℕ) (F : G.Readout) (x : Vertex a → G.Space) : ℂ :=
  conj (∏ w ∈ (univ.erase (∅ : Vertex a)), Gowers.twist w.card (F (x w)))

lemma dualFn_continuous (a : ℕ) (F : G.Readout) : Continuous (G.dualFn a F) := by
  apply Complex.continuous_conj.comp
  apply continuous_finsetProd
  intro w _
  unfold Gowers.twist
  split
  · exact F.continuous.comp (continuous_apply _)
  · exact Complex.continuous_conj.comp (F.continuous.comp (continuous_apply _))

lemma dualFn_unit (a : ℕ) {F : G.Readout} (hf : ∀ x, ‖F x‖ ≤ 1) (x : Vertex a → G.Space) :
    ‖G.dualFn a F x‖ ≤ 1 := by
  rw [dualFn,Complex.norm_conj,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun w _ => by rw [Gowers.norm_twist]; exact hf _

lemma dualFn_marked (a : ℕ) (F B : G.Readout) (x : Vertex a → G.Space) :
    B (x ∅) * conj (G.dualFn a F x) =
    G.productAt (fun w => if w = ∅ then ⇑B else ⇑F) x := by
  rw [dualFn,Complex.conj_conj,productAt,← mul_prod_erase _ _ (mem_univ (∅ : Vertex a)),if_pos rfl]
  apply congrArg (B (x ∅) * ·)
  exact prod_congr rfl fun w hw => by rw [if_neg (mem_erase.mp hw).1]

lemma dualFn_action (a : ℕ) (ha : 1 ≤ a) {F : G.Readout} {z : Vec d} {c : ℂ}
    (he : ∀ x, F (G.leftAction z x) = c * F x) (hc : ‖c‖ = 1)
    (x : Vertex a → G.Space) :
    G.dualFn a F (G.diagonal a z x) = c * G.dualFn a F x := by
  have hprod : (∏ w : Vertex a, Gowers.twist w.card c) = 1 := by
    cases a with
    | zero => omega
    | succ a =>
      rw [Gowers.prod_vertices_succ,← prod_mul_distrib]
      apply prod_eq_one
      intro w _
      rw [card_insert_of_notMem (Gowers.zero_notMem_succ _),Gowers.twist_succ,
        Complex.mul_conj',Gowers.norm_twist,hc,Complex.ofReal_one,one_pow]
  rw [← mul_prod_erase _ _ (mem_univ (∅ : Vertex a))] at hprod
  change c * _ = 1 at hprod
  have hp : conj (∏ w ∈ univ.erase (∅ : Vertex a), Gowers.twist w.card c) = c := by
    have hc' : c * conj c = 1 := by rw [Complex.mul_conj',hc,Complex.ofReal_one,one_pow]
    have hne : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
    exact (congrArg conj (mul_left_cancel₀ hne (hprod.trans hc'.symm))).trans (Complex.conj_conj c)
  simp only [dualFn,diagonal,he,Gowers.twist_mul,prod_mul_distrib,map_mul,hp]

#print axioms vertex_lifts
#print axioms dualFn_action

end Cyclic.Orders.Nil.Model
end
