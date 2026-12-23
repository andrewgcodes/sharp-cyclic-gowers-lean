import OrdersMomentsTerms

/-! Evaluation and extraction in the tensor model. Estimates are local
at the supplied set S of arguments. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row)
variable {e n d L M B : ℕ} {I J H : Type} [Fintype I] [Fintype J] [DecidableEq I]
  [AddCommGroup H] {U D K : Finset (H → ℝ)}
  {p : J → I → ℤ} {u : J → Row d} {F : Fin d → H → ℝ}

def synth (e : ℕ) (a : (Fin e → I) → Row d) (F : Fin d → H → ℝ) (x : I → H) :=
  ∑ r, pair (a r) (fun j => pol (F j) (x ∘ r))

omit [DecidableEq I] in
lemma interpolation (p : J → I → ℤ) (u : J → Row d) (F : Fin d → H → ℝ) (x : I → H) :
    synth e (series p u) F x =
      ∑ j, ∑ l, (u j l : ℝ) * interpolate (fun t => pol (F l) (x ∘ t))
        (fun _ : Fin e => p j) := by
  simp only [synth,pair_series,interpolate,mul_sum,symbol]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma eval_gap (hb : Bounded p u n L) (hc : Controls e B M U D)
    (hf : ∀ l, F l ∈ U) (hn : 1 ≤ n) (hL : (e+1)*n ≤ 2^B)
    {S : Finset H} {x : I → H} (hx : ∀ i, Span S 1 (x i))
    (hd : ∀ l j, N (e-1) M D S (defect e (F l) (lin (p j) x))) :
    N (e-1) (Fintype.card J + (d + (L + (extensionSize n e + M + 1)))) D S
      (coeff e • expression p u F x - synth e (series p u) F x) := by
  rw [interpolation]
  have he : coeff e • expression p u F x =
      ∑ j, ∑ l, (u j l : ℝ) * (coeff e • F l (lin (p j) x)) := by
    simp only [expression,pairFn,pair,smul_sum,zsmul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine weighted_error (f := fun j l => coeff e • F l (lin (p j) x))
    (g := fun j l => interpolate (fun t => pol (F l) (x ∘ t)) (fun _ : Fin e => p j)) u hb.2 ?_
  intro j l
  have h₁ := hc.expansion (hf l) hx hn hL (p := fun _ => p j) (fun _ => hb.1 j)
  have h₂ := (hd l j).mono (Nat.le_add_left _ (extensionSize n e))
  have herr := h₁.sub h₂
  simp only [gap,defect,Pi.sub_apply,Pi.smul_apply,diag] at herr
  rw [sub_sub_sub_cancel_left] at herr
  exact herr

lemma test_gap (hb : Bounded p u n L) (hc : Controls e B M U D)
    (hf : ∀ l, F l ∈ U) (hn : 1 ≤ n) (hL : (e+1)*n ≤ 2^B)
    {S : Finset H} {h : Fin e → H} (hh : ∀ i, Span S 1 (h i)) (t : Fin e → I) :
    N (e-1) (Fintype.card J + (d + (L + (extensionSize n e + M)))) D S
      (Propagate.delta (expression p u F) (inject t h) 0 -
        pol (pairFn (series p u t) F) h) := by
  have he := expr_delta p u F (AddMonoidHom.id _) (inject t h) 0
  change Propagate.delta (expression p u F) (inject t h) 0 =
    ∑ j, ∑ l, (u j l : ℝ) *
      Propagate.delta (fun y => F l (lin (p j) y)) (inject t h) 0 at he
  rw [he,pair_pol,pair_series]
  refine weighted_error (f := fun j l =>
    Propagate.delta (fun y => F l (lin (p j) y)) (inject t h) 0)
    (g := fun j l => symbol (p j) t • pol (F l) h) u hb.2 ?_
  intro j l
  rw [test_pull]
  exact hc.scale (hf l) hh hn hL (z := fun i => p j (t i)) (fun _ => coeff_span (hb.1 j) _)

lemma expr_high {X : Type} [AddCommGroup X] (hb : Bounded p u n L)
    (hc : Controls e B M U D) (hf : ∀ l, F l ∈ U) (φ : X →+ (I → H))
    (q : Params (e+1) X) {S : Finset H}
    (hw : ∀ j w, Span S (2^B) (lin (p j) (φ (slot w q)))) :
    N (e-1) (Fintype.card J + (d + (L + M))) D S
      (alt (fun w => expression p u F (φ (slot w q)))) := by
  rw [show alt (fun w => expression p u F (φ (slot w q))) =
    Propagate.delta (expression p u F ∘ φ) q.1 q.2 from rfl,expr_delta]
  refine N.sum (by simpa using Propagate.le_two (Fintype.card J)) ?_
  intro j _
  refine N.sum (by simpa using Propagate.le_two d) ?_
  intro l _
  refine N.zsmul ?_ (hb.2 j l)
  rw [delta_linear,delta_linear]
  apply hc _ (hf l)
  intro w
  have he (ψ : X →+ H) : slot w (ψ ∘ q.1,ψ q.2) = ψ (slot w q) := by
    simp only [Moments.slot_eq,map_add,map_sum,Function.comp_apply]
  exact (he ((mapLin (p j)).comp φ)) ▸ hw j w

end Reduce
#print axioms Reduce.eval_gap
#print axioms Reduce.test_gap
end Cyclic.Orders.Agreement
end
