import Coord

/-!
The ordered exponential coordinates give the ambient group, filtration,
and lattice in the same basis. Every terminal segment of the basis spans
an ideal, including segments that split a weight layer.
-/
noncomputable section
namespace Cyclic.Coord.Model
open scoped ContDiff Manifold BigOperators commutatorElement
set_option autoImplicit false

variable {d : ℕ} (G : Model d)

lemma partial_product (x : Vec d) (n : ℕ) (hn : n ≤ d) :
    (List.ofFn fun i : Fin n =>
      G.generator (i.castLE hn) (Multiplicative.ofAdd (x (i.castLE hn)))).prod =
      G.ofVec (cut x n) := by
  induction n with
  | zero => rw [List.ofFn_zero,List.prod_nil,cut_zero]; rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
    let h := Nat.le_of_succ_le hn
    let i : Fin d := ⟨n, hn⟩
    change (List.ofFn fun j : Fin n =>
        G.generator (j.castLE h) (Multiplicative.ofAdd (x (j.castLE h)))).prod *
        G.generator i (Multiplicative.ofAdd (x i)) = G.ofVec (cut x (i.val + 1))
    rw [ih h, G.cut_succ]
    rfl

theorem ordered_product (x : Vec d) :
    (List.ofFn fun i => G.generator i (Multiplicative.ofAdd (x i))).prod = G.ofVec x := by
  have h := G.partial_product x d le_rfl
  rw [cut_full] at h
  exact h

theorem adapted_bracket (i j k : Fin d) (h : k ≤ i ∨ k ≤ j) :
    G.basis.repr ⁅G.basis i,G.basis j⁆ k = 0 := by
  rw [← G.bracket_eq_lie]
  apply G.bracket_low
  rcases h with hi|hj
  · exact lt_of_le_of_lt (G.sorted hi) (Nat.lt_add_of_pos_right (G.positive j))
  · exact lt_of_le_of_lt (G.sorted hj) (Nat.lt_add_of_pos_left (G.positive i))

theorem generator_mem (x : Vec d) :
    (List.ofFn fun i => G.generator i (Multiplicative.ofAdd (x i))).prod ∈ G.lattice ↔
      ∀ i, ∃ n : ℤ, x i = n := by
  rw [G.ordered_product]
  rfl

#print axioms ordered_product
#print axioms adapted_bracket
#print axioms generator_mem
end Cyclic.Coord.Model
