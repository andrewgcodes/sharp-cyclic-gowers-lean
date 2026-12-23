import SharpControlBinomial

/-! Lowering a single coordinate of weight two or three while retaining
the group, lattice and ordered axes. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {i : Fin d}

lemma lower_weights {w w' : Fin d → ℕ} (hw : ∀ j, w' j ≤ w j) {k f}
    (h : Cross w k f) : Cross w' k f := by
  induction h with
  | zero => exact .zero
  | pair i j => exact .mono (Nat.add_le_add (hw i) (hw j)) (.pair i j)
  | left i _ ih => exact .mono (Nat.add_le_add_right (hw i) _) (.left i ih)
  | right i _ ih => exact .mono (Nat.add_le_add_right (hw i) _) (.right i ih)
  | scale q _ ih => exact .scale q ih
  | add _ _ ih ig => exact ih.add ig
  | mono e _ ih => exact ih.mono e

def First (G : Model d) (i : Fin d) := ∀ j, G.w j = G.w i → i ≤ j

namespace Demote

def wt (G : Model d) (i j : Fin d) := if j = i then G.w i - 1 else G.w j
lemma wt_le (j : Fin d) : wt G i j ≤ G.w j := by
  by_cases h : j = i <;> simp [wt,h]


lemma sorted (hf : First G i) : Monotone (wt G i) := by
  intro a b hab
  have he := G.sorted hab
  by_cases h : b = i
  · subst b
    by_cases e : a = i
    · rw [e]
    have ht : G.w a ≠ G.w i := fun h => e (le_antisymm hab (hf a h))
    simp only [wt,if_neg e,if_true]
    omega
  rw [show wt G i b = G.w b from if_neg h]
  exact (wt_le _).trans he

def model (hr : ReducedLaw G i) (hf : First G i) (hi : 2 ≤ G.w i) : Model d where
  w := wt G i
  positive j := by
    by_cases e : j = i
    · simp only [wt,e,if_true];omega
    simpa only [wt,if_neg e] using G.positive j
  degree j := (wt_le _).trans (G.degree j)
  sorted := sorted hf
  mul := G.mul
  assoc := G.assoc
  ordered := G.ordered
  law j := by
    apply lower_weights wt_le
    by_cases e : j = i
    · subst j;simpa only [wt,if_true] using! hr
    simpa only [wt,if_neg e] using G.law j
  mul_integral := G.mul_integral

variable (hr : ReducedLaw G i) (hf : First G i) (hi : 2 ≤ G.w i)

theorem cost_lt : cost (model hr hf hi) < cost G := by
  refine Finset.sum_lt_sum (fun j _ => wt_le j) ⟨i,Finset.mem_univ _,?_⟩
  change wt G i i < G.w i
  simp only [wt,if_true]
  omega

lemma on_space : ∃ q : (model hr hf hi).Space → G.Space, Continuous q ∧
    ∀ x, q ((model hr hf hi).project x) = G.project x :=
  descend_map (f := id) continuous_id (fun h => h)

lemma reduce (g : Cycle G p) (hb : curveGrading.deg (G.w i - 1) (fun n => g.path n i)) :
    ∃ g' : Cycle (model hr hf hi) p, g'.path = g.path := by
  refine ⟨⟨g.path,?_,g.zero,g.periodic⟩,rfl⟩
  intro j
  change curveGrading.deg (wt G i j) (fun n => g.path n j)
  by_cases e : j = i
  · subst j;simpa only [wt,if_true] using hb
  simpa only [wt,if_neg e] using! g.curve j

#print axioms model
#print axioms cost_lt
#print axioms reduce
end Demote
end Cyclic.Sharp.Balance
