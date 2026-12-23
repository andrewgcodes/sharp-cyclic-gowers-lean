import OrdersMomentsLower

/-! Simultaneous lower dictionaries for the polar expansions at original
forms and at vertex forms. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Propagate
open Moments (Row)
variable {k d e n L M B : ℕ} {H I : Type} [AddCommGroup H] [Fintype I]

def Prepared (e n M : ℕ) (F : Fin d → H → ℝ) (D : Finset (H → ℝ)) :=
  ∃ B, (e+1)*n ≤ 2^B ∧ Controls e B M (univ.image F) D ∧
    ∀ l, Local (e-1) n M D (defect e (F l))

omit [Fintype I] in
lemma Bounded.weaken {p : I → Var k → ℤ} {a : I → Row d} (h : Bounded p a n L)
    {b m : ℕ} (hb : n ≤ b) (hm : L ≤ m) : Bounded p a b m :=
  ⟨fun j => (h.1 j).mono hb, fun j l => (h.2 j l).trans (pow_le_pow_right₀ (by norm_num) hm)⟩

def evalSize (n e M L d r : ℕ) := r + (d + (L + (extensionSize n e + M + 1)))

lemma Prepared.apply {p : I → Var k → ℤ} {a : I → Row d} {F : Fin d → H → ℝ}
    {D : Finset (H → ℝ)} (h : Prepared e n M F D) (hn : 1 ≤ n)
    (hb : Bounded p a n L) (c : Params k H) :
    N (e-1) (evalSize n e M L d (Fintype.card I)) D (points c)
      (coeff e • expression p a F (tuple c) - synth e (series p a) F (tuple c)) := by
  obtain ⟨B,hB,hc,hf⟩ := h
  have hx (i) : Span (points c) 1 (tuple c i) := Span.atom (tuple_points i)
  exact eval_gap hb hc (fun j => mem_image_of_mem F (mem_univ j)) hn hB hx
    (fun l j => hf l _ _ (by simpa using span_lin (hb.1 j) hx))

theorem prepare (e n a b : ℕ) (he : 1 ≤ e) (hprev : Exact (e-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
      ∀ {d : ℕ} {F : Fin d → Domain p a b → ℝ}, d ≤ L → (∀ j, NP e L (F j)) →
      ∃ D, Dict (e-1) (L^C) D ∧ Prepared e n (L^C) F D := by
  obtain ⟨r,hr,hH⟩ := hierarchy e he
  obtain ⟨s,hs,hS⟩ := homogenize e a b he hprev
  obtain ⟨t,ht,hT⟩ := localize (e-1) n
  obtain ⟨C,hC,hc⟩ := ((Rate.self.add (.const ((e+1)*n))).pow r).add ((Rate.self.pow s).pow t)
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := hS L hL
  refine ⟨P,?_⟩
  intro p _ hp d F hd hf
  let dec : DecidableEq (Domain p a b → ℝ) := fun x y => Classical.propDecidable (x=y)
  have hF := dict_image hd hf
  obtain ⟨J,hJ,hg⟩ := hP hp hF
  obtain ⟨K,hK,hk⟩ := hT (hL.trans (le_pow hs)) hJ
  have hle : L ≤ L + (e+1)*n := Nat.le_add_right _ _
  obtain ⟨D,hD,hc'⟩ := hH (hL.trans hle) (hF.mono hle)
  have hcost := hc L hL
  dsimp only at hcost
  refine ⟨D ∪ K,(dict_union hD hK).mono hcost,_,(Nat.le_add_left _ _).trans (le_two _),
    controls_enlarge hc' (by omega) subset_union_left,?_⟩
  intro j S x hx
  have h₁ := hk _ (hg (F j) (mem_image_of_mem _ (mem_univ j))) S x hx
  exact h₁.weaken le_rfl (by omega) subset_union_right (Subset.refl _)

end Reduce
#print axioms Reduce.prepare
end Cyclic.Orders.Agreement
end
