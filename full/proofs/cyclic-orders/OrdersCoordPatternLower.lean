import OrdersCoordPatternAlgebra
import OrdersShortAgreementClose

/-! Simultaneous lower lists for the pattern and every possible
base change. All choices precede the mixed difference directions. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Pattern
open Finset Propagate
open scoped Classical
set_option autoImplicit false
variable {m j k e L B : ℕ} {H : Type} [AddCommGroup H]

/-- One list suffices for all bases and increments of cost one.
Zero is allowed, so the zero-base shift uses no extra generator. -/
theorem reduce_all (e : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L →
      ∀ {A : Finset (H → ℝ)}, Dict (e+1) L A →
      ∃ F, Dict e (L^C) F ∧ ∀ f ∈ A, ∀ (S : Finset H) (t : Fin (e+2) → H) (x : H),
        Span S 1 x → (∀ i, Span S 1 (t i)) → N e (L^C) F S (delta f t x) := by
  obtain ⟨a,ha,hlo⟩ := Propagate.lower e
  obtain ⟨b,hb,hcl⟩ := Propagate.close e
  have r := Rate.self.pow a
  have s := r.pow b
  obtain ⟨C,hC,hsize⟩ := s.add (r.add (cost_rate e s (Rate.const (e+3))))
  refine ⟨C,hC,?_⟩
  intro H inst L hL A hA
  obtain ⟨D,hD,hc⟩ := hlo hL hA
  obtain ⟨F,hDF,hF,ht⟩ := hcl (hL.trans (le_pow ha)) hD
  have hdim := hsize L hL
  dsimp only at hdim
  have hc' : Chain e (L^a) A F := by
    intro f hf q
    exact (hc f hf q).enlarge (image_mono _ (product_subset_product hDF (Subset.refl _)))
  refine ⟨F,hF.mono (by omega),?_⟩
  intro f hf S t x hx ht'
  have hq (w : Word (e+2)) : Span S (2^(e+3)) (slot w (t,x)) :=
    (slot_span hx ht' w).mono (by rw [mul_one,add_comm 1]; exact le_two (e+3))
  exact (hc'.reduce (ht.value S (e+3)) hf (t,x) hq).mono (by omega)

structure Prepared (e B : ℕ) (F : Finset (H → ℝ)) (f : Word m → H → ℝ) : Prop where
  dict : Dict e B F
  tests : 2^m ≤ B
  depth : e+1 ≤ B
  cube : ∀ q : Params (e+2) (Fin m → H),
    N e B F (inputs (Pattern.tests H m) ∅ q) (alt (fun w => expression f (slot w q)))
  shift : ∀ (τ : Fin (e+1) → Fin m) (t : Fin (e+1) → H) (x : H),
    N e B F (points (t,x)) (delta (moment f τ) t 0 - delta (moment f τ) t x)

lemma pattern_cube {F : Finset (H → ℝ)} {f : Word m → H → ℝ}
    (hf : ∀ u, ∀ (S : Finset H) (t : Fin (e+2) → H) (x : H),
      Span S 1 x → (∀ i, Span S 1 (t i)) → N e L F S (delta (f u) t x))
    (q : Params (e+2) (Fin m → H)) :
    N e (m+L) F (inputs (tests H m) ∅ q) (alt (fun w => expression f (slot w q))) := by
  change N _ _ _ _ (delta (expression f) q.1 q.2)
  unfold expression
  rw [delta_sum (fun u y => f u (read H u y))]
  apply N.sum (by simp [Word])
  intro u _
  rw [delta_comp]
  let c : Params (e+2) H := (fun i => read H u (q.1 i),read H u q.2)
  exact (hf u (points c) c.1 c.2 (Span.atom (base_mem c))
    (fun i => Span.atom (step_mem c i))).enlarge (subset_inputs u q)

lemma pattern_shift {F : Finset (H → ℝ)} {f : Word m → H → ℝ}
    (hf : ∀ u, ∀ (S : Finset H) (t : Fin (e+2) → H) (x : H),
      Span S 1 x → (∀ i, Span S 1 (t i)) → N e L F S (delta (f u) t x))
    (τ : Fin (e+1) → Fin m) (t : Fin (e+1) → H) (x : H) :
    N e (m+L) F (points (t,x)) (delta (moment f τ) t 0 - delta (moment f τ) t x) := by
  have h := delta_cons (moment f τ) t 0 x
  rw [zero_add] at h
  rw [← h]
  unfold moment
  rw [delta_sum (fun u y => if ∀ i, τ i ∈ u then f u y else 0)]
  apply N.sum (by simp [Word])
  intro u _
  by_cases hu : ∀ i, τ i ∈ u
  · simp only [if_pos hu]
    refine hf u _ _ _ Span.nil fun i => ?_
    cases i using Fin.cases with
    | zero => exact Span.atom (base_mem (t,x))
    | succ i => exact Span.atom (step_mem (t,x) i)
  simp only [if_neg hu,delta_const]
  exact N.zero

theorem prepare (e m : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L → ∀ (f : Word m → H → ℝ),
      (∀ u, NP (e+1) L (f u)) → ∃ F, Prepared e (L^C) F f := by
  obtain ⟨a,ha,h⟩ := reduce_all e
  obtain ⟨C,hC,hsize⟩ := (Rate.const (2^m+e+1+m)).add
    (((Rate.const (2^m)).add Rate.self).pow a)
  refine ⟨C,hC,?_⟩
  intro H inst L hL f hf
  have hnn : 1 ≤ (2:ℕ)^m := Nat.one_le_two_pow
  let A := (univ : Finset (Word m)).image f
  have hA : Dict (e+1) (2^m+L) A := by
    refine ⟨card_image_le.trans (by simp [Word]),?_⟩
    intro g hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact (hf u).mono (by omega)
  obtain ⟨F,hF,hred⟩ := h (by omega) hA
  have hu (u) := hred (f u) (mem_image_of_mem _ (mem_univ u))
  have hdim := hsize L hL
  dsimp only at hdim
  exact ⟨F,hF.mono (by omega),by omega,by omega,fun q => (pattern_cube hu q).mono (by omega),
    fun τ t x => (pattern_shift hu τ t x).mono (by omega)⟩

#print axioms reduce_all
#print axioms prepare
end Cyclic.Orders.Agreement.Pattern
