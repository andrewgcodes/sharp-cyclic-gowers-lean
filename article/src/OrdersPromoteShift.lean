import OrdersPromoteProject
import OrdersPromotePair
import OrdersPromotePermute

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d a : ℕ} {G : Model d} {c b : Vertex a → Vec d} {δ η : ℝ}

namespace Model

def Changes (G : Model d) (c : Vertex a → Vec d) (δ : ℝ) : Prop :=
  ∀ F : Vertex a → G.Space → ℂ, (∀ w, Continuous (F w)) → (∀ w x, ‖F w x‖ ≤ 1) →
    ‖G.mixed a (fun w x => F w (G.leftAction (c w) x)) - G.mixed a F‖ ≤ δ

lemma Changes.mono (h : G.Changes c δ) (hle : δ ≤ η) : G.Changes c η :=
  fun F hc hf => (h F hc hf).trans hle

lemma Cube.changes (h : G.Cube c) : G.Changes c 0 := by
  intro F hc _
  rw [G.mixed_translate hc h,sub_self,norm_zero]

lemma Changes.mul (h : G.Changes c δ) (h' : G.Changes b η) :
    G.Changes (fun w => G.mul (c w) (b w)) (δ+η) := by
  intro F hc hf
  let P := fun w x => F w (G.leftAction (c w) x)
  simp only [G.action_mul]
  rw [add_comm δ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G.mixed a P) _).trans
    (add_le_add (h' P (fun w => (hc w).comp (G.continuous_leftAction _))
       (fun w _ => hf w _)) (h F hc hf))

lemma Changes.inv (h : G.Changes c δ) : G.Changes (fun w => G.inv (c w)) δ := by
  intro F hc hf
  have hh := h (fun w x => F w (G.leftAction (G.inv (c w)) x))
    (fun w => (hc w).comp (G.continuous_leftAction _)) (fun w _ => hf w _)
  rw [norm_sub_rev]
  simpa only [← G.action_mul,G.inv_mul,G.action_zero] using hh

lemma Changes.comm (h : G.Changes c δ) (h' : G.Changes b η) :
    G.Changes (fun w => G.comm (c w) (b w)) (δ+η+(η+δ)) :=
  (h.mul h').mul (h'.mul h).inv

lemma Changes.of_permute (σ : Equiv.Perm (Fin a)) (h : G.Changes (c ∘ σ.finsetCongr.symm) δ) :
    G.Changes c δ := by
  intro F hc hf
  rw [← G.mixed_permute σ hc,← G.mixed_permute σ
    (F := fun w x => F w (G.leftAction (c w) x))
    (fun w => (hc w).comp (G.continuous_leftAction _))]
  exact h _ (fun _ => hc _) (fun _ => hf _)

end Model
namespace Pair
open Model

lemma pair_changes {p : Vertex (a+1) → Vec d}
    (hl : ∀ w, p (lower 0 w) = c w) (hu : ∀ w, p (upper 0 w) = c w)
    (h : ∀ t, (H G).Changes (fun w => twistPair G t (c w)) δ) :
    G.Changes p δ := by
  intro F hc hf
  let Q := fun w x => F w (G.leftAction (p w) x)
  obtain ⟨hi,he⟩ := mixed_integral G (F := Q)
    (fun w => ((hc w).comp (G.continuous_leftAction _)).measurable)
    (fun w => ⟨1,fun _ => hf w _⟩)
  obtain ⟨hi',he'⟩ := mixed_integral G (F := F) (fun w => (hc w).measurable)
    (fun w => ⟨1,hf w⟩)
  change ‖G.mixed _ Q - _‖ ≤ _
  rw [he,he',← integral_sub hi hi']
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  have heq : paired G Q z = fun w x =>
      paired G F z w ((H G).leftAction (twistPair G (G.inv (shift G z)) (c w)) x) := by
    funext w x
    simp only [paired,Q,hl,hu,fst_action,snd_action,twist_left,twist_right,G.inv_inv,
      ← G.action_mul,G.assoc,G.mul_inv_cancel]
  rw [heq]
  apply h
  · intro w
    exact ((hc _).comp (fst_continuous G)).mul
      (Complex.continuous_conj.comp ((hc _).comp
        ((G.continuous_leftAction _).comp (snd_continuous G))))
  intro w x
  rw [paired,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)

#print axioms pair_changes
end Pair
end Cyclic.Orders.Nil
end
