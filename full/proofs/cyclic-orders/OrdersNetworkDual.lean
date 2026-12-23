import OrdersNetworkLines

/-! For a relative law on the optimizer's support, each line controlled
by a slot costs at most the common slot gap. A triple observation controls
the remaining line on each same-colour edge. -/
noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}
open Root (Index sign)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {μ ν : Law (Params d H)}

lemma useful (h : sublaw μ ν) (u v : Word d) {a b : Index d} (hab : a ≠ b)
    (s : Bool) (hs : s ≠ decide (sign u a = sign u b) ∨ s ≠ decide (sign v a = sign v b)) :
    loss μ ν a b s ≤ gap μ ν u v := by
  simp only [loss,edgeMap,if_neg hab,gap]
  rcases hs with hu|hv
  · linarith only [divAt_mono h (Root.slot_factor u a b s hu), divAt_le h (slot v)]
  · linarith only [divAt_mono h (Root.slot_factor v a b s hv), divAt_le h (slot u)]

lemma crossing (h : sublaw μ ν) (u v : Word d) (a b : Index d)
    (hc : colour u v a ≠ colour u v b) :
    edge μ ν a b ≤ 2 * gap μ ν u v := by
  have hab : a ≠ b := fun he => hc (congrArg _ he)
  have h₁ (s) : loss μ ν a b s ≤ gap μ ν u v := by
    apply useful h u v hab s
    by_cases hs : s = decide (sign u a = sign u b)
    · exact Or.inr (hs.trans_ne (colour_pair hc))
    exact Or.inl hs
  rw [edge,two_mul]
  exact add_le_add (h₁ _) (h₁ _)

lemma inside_edge (h : sublaw μ ν) (u v : Word d) {a b c i j : Index d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hij : i ≠ j)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c) :
    edge μ ν i j ≤ gap μ ν u v + face μ ν a b c := by
  have hp (s) : loss μ ν i j s ≤ face μ ν a b c := by
    simp only [loss,edgeMap,if_neg hij,face,faceMap,if_neg
      (show ¬(a = b ∨ a = c ∨ b = c) by tauto)]
    exact sub_le_sub_left (divAt_mono h (Root.triple_factor a b c i j s hi hj)) _
  rw [edge]
  cases he : decide (sign u i = sign u j) with
  | false =>
    exact add_le_add (useful h u v hij true (Or.inl (by rw [he];decide))) (hp _)
  | true =>
    rw [add_comm (loss μ ν i j true)]
    exact add_le_add (useful h u v hij false (Or.inl (by rw [he];decide))) (hp _)

lemma index_size (hd : 10 ≤ d+1) : 10 ≤ size (Index d) := by
  rw [size,Fintype.card_fin]
  exact_mod_cast hd

theorem dual (hd : 10 ≤ d+1) (h : sublaw μ ν) {u v : Word d} (ha : apart u v) :
    pairs (edge μ ν) ≤ slots (Index d) * gap μ ν u v + price (Index d) * triples (face μ ν) := by
  apply bound (index_size hd) (colour_balanced ha) _ _ (gap_nn h u v) (edge_diag h)
    (face_nn h) (crossing h u v)
  intro a b c hab hac hbc
  exact ⟨inside_edge h u v hab hac hbc hab (by simp) (by simp),
    inside_edge h u v hab hac hbc hac (by simp) (by simp),
    inside_edge h u v hab hac hbc hbc (by simp) (by simp)⟩

#print axioms dual
end Charge
end Cyclic.Orders
end
