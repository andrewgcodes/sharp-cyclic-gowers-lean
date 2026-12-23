import OrdersOrderedMetricTools
import OrdersCoefficientsDefs
import OrdersCoefficientsAlphabet
import OrdersReturnMixed

/-! Mixed extension in one variable. The suffix tags stay joint in x,
the metric cost stays pointwise, and every value of the extension is
a signed sum of three labels from the active first domain. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]


omit [Module ℚ V] [Fintype H] in
lemma exact_chain (C : Balls V) {F : Row r H V} (hF : A r n F) :
    Coefficients.chain C r n F := by
  induction r with
  | zero => trivial
  | succ r ih =>
    obtain ⟨hs,P,hP,h⟩ := A_succ.mp hF
    refine chain_succ.mpr ⟨fun a => ih (hs a),P,fun i => ih (hP i),fun a b => ?_⟩
    obtain ⟨i,hi⟩ := h a b
    exact ⟨i,repack hi (fun z => by rw [sub_self]; exact C.zero _)⟩

omit [Module ℚ V] in
theorem mixed (C : Balls V) (hn : 1 ≤ n)
    (u : H) (S : H → Prop) (F F' F'' : H → Row r H V)
    (hf : ∀ t, S t → A r n (F t))
    (h : eps n ≤ pr (fun q : H × H => S q.1 ∧ tag C r n
      (F q.1 + F' q.2 + F'' (u-q.1-q.2)))) :
    ∃ G : Row (r+1) H V, Coefficients.chain C (r+1) (mixedCost*n) G ∧
      eps (mixedCost*n) ≤ pr (fun a => S a ∧ slice G a = F a) ∧
      ∀ a, ∃ x y z, S x ∧ S y ∧ S z ∧ slice G a = F x - F y + F z := by
  let b := tag_bounds (H := H) C r
  rw [Cube.le_pr,Counting.size_prod,← pow_two] at h
  have hc := (b.balls n).mixed_count S F F' F'' u _ _ (eps_pos n) h (by
    intro i j hij
    exact ⟨hij.1,show tag C r (1*n) _ from by rw [one_mul]; exact hij.2⟩)
  have hh : eps (4*n) * Counting.size H ^ 3 ≤ Counting.num ((b.balls (4*n)).inQuad S F) := by
    rw [Nat.mul_comm 4 n, eps_pow]
    refine hc.trans (Counting.num_mono ?_)
    intro z hz
    refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,?_⟩
    have h' := hz.2.2.2.2.2
    simp only [Balls.scaled,Bounds.balls,mul_one,one_mul,Nat.mul_comm n 4] at h' ⊢
    exact h'
  obtain ⟨G,hg,hp,ha,hw⟩ := (chain_bounds C r).extend b (l := 4*n) (by omega)
    S F (fun t ht => exact_chain C ((hf t ht).mono (by omega))) hh
  rw [show mixedCost*n = extendCost*(4*n) by unfold mixedCost extendCost; ring]
  exact ⟨glue G,chain_succ.mpr (by simp only [slice_glue]; exact ⟨hg,hp⟩),
    by simp only [slice_glue]; exact ha, by simp only [slice_glue]; exact hw⟩

def lineError (r n : ℕ) (Q : V → Prop) (F : Row r H (H → V)) :=
  ∃ g : Row r H (H → V), D r n g ∧ ∀ z x, Q (F z x - g z x)

omit [Module ℚ V] [AddCommGroup H] [Fintype H] in
lemma lineError.tag_of {Q : V → Prop} {C : Balls V} {F : Row r H (H → V)}
    (h : lineError r n Q F) (hl : n ≤ l) (he : ∀ x, Q x → C.near l x) :
    tag (pointBalls H C) r l F := by
  obtain ⟨g,hg,hq⟩ := h
  exact repack (hg.mono hl) (fun z x => he _ (hq z x))

#print axioms mixed
end Cyclic.Orders.Return.Metric
end
