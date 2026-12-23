import DenomExactBox
import ShortIndividualMetric

/-! The metric mixed-sum corollary with rational-box errors. Separating
the two parameters keeps the density loss independent of alphabet size. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


theorem popular {X : Type} [Fintype X] [Nonempty X] (A : X → Prop) (R : ℝ) :
    1/R ≤ pr A ↔ size X/R ≤ num A := by
  rw [le_pr, div_mul_eq_mul_div, one_mul]

theorem frequent {X I : Type} [Fintype X] [Nonempty X] {S : Finset I}
    {A : X → Prop} (P : I → X → Prop)
    (hk : 2 ≤ K) (hs : len S ≤ K^b) (ha : 1/K^a ≤ pr A)
    (h : ∀ x, A x → ∃ i ∈ S, P i x) :
    ∃ i ∈ S, 1/K^(a+b) ≤ pr (P i) := by
  have hp : 0 < K := by linarith
  rw [pow_add]
  exact pr_claim S P (by positivity) hs (by positivity) (ha.trans (pr_mono h))

theorem lift_scale (ha : 1 ≤ a) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) :
    n ≤ n*a ∧ 2 ≤ n*a ∧ 2 ≤ K^a ∧ K^a ≤ 2^(n*a) := by
  have h : n ≤ n*a := Nat.le_mul_of_pos_right _ ha
  have hp : 1 ≤ K := by linarith
  refine ⟨h,hn.trans h,hk.trans ?_,?_⟩
  · simpa only [pow_one] using pow_le_pow_right₀ hp ha
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hkn _

omit [AddCommGroup H] [AddCommGroup V] in
theorem symbols_le (A : H → Prop) (f : H → V) :
    (Cyclic.symbols A f : ℝ) ≤ len (values f) := by
  apply Nat.cast_le.mpr
  exact card_le_card (image_mono f (filter_subset _ _))

omit [AddCommGroup H] [AddCommGroup V] in
theorem symbols_pos {A : H → Prop} (f : H → V) {x : H} (hx : A x) :
    0 < Cyclic.symbols A f :=
  card_pos.mpr ⟨f x,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

def metricLength (a n : ℕ) := (n*a)^208000
def metricLoss (a : ℕ) := a*288308

theorem mixed_box (A : H → Prop) (f g j : H → V) (E : H × H → Prop)
    (P : Fin d → V) (b : ℕ) (ha : 1 ≤ a)
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hf : len (values f) ≤ 2^n)
    (he : 1/K^a ≤ pr E)
    (h : ∀ i k, E (i,k) → A i ∧ RBox b P (f i+g k+j (0-i-k))) :
    ∃ (S : H → Prop) (r : ℕ) (W : Fin r → V),
      (∀ x, S x → A x) ∧ size H/K^(metricLoss a) ≤ num S ∧
      r ≤ d+(1+metricLength a n) ∧
      ∀ x, S x → RBox ((b+1)*(64*metricLength a n)+1) W (f x) := by
  obtain ⟨hn',hm,hk',hl⟩ := lift_scale ha hn hk hkn
  have hp : 0 < K := by linarith
  rw [le_pr, size_prod, ← sq] at he
  have hmix := metric_mixed (words b P) A f g j 0 E (1/K^a) (by positivity) he
    (fun i k hE => ⟨(h i k hE).1,near_one (h i k hE).2⟩)
  have h4 : 2 ≤ (K^a)^4 := hk'.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K^a) (show 1 ≤ 4 by decide))
  have heq : max 2 (1/(1/K^a)^4) = (K^a)^4 := by
    rw [one_div,one_div,inv_pow,inv_inv,max_eq_right h4]
  dsimp only at hmix
  rw [heq] at hmix
  obtain ⟨S,x₀,T,Q,hS,hs,hx,hQ,hT,_,hspan⟩ := hmix
  have halph : (Cyclic.symbols A f : ℝ) ≤ 2^(n*a) :=
    (symbols_le A f).trans (hf.trans (pow_le_pow_right₀ (by norm_num) hn'))
  have hq : Q ≤ metricLength a n := Nat.cast_le (α := ℝ) |>.mp
    (hQ.trans (Short.Individual.metric_length hm hk' hl (symbols_pos f (hS _ hx)) halph))
  refine ⟨S,d+(1+T.card),Fin.append P (Fin.append (fun _ : Fin 1 => f x₀) (enum T)),
    hS,?_,Nat.add_le_add_left (Nat.add_le_add_left (hT.trans hq) 1) d,?_⟩
  · have he' : Real.exp (-(72077 * Real.log ((K^a)^4))) = (K^(metricLoss a))⁻¹ := by
      rw [Real.exp_neg, show (72077:ℝ) = (↑(72077:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by positivity), ← pow_mul, ← pow_mul]
      rfl
    rw [he',inv_mul_eq_div] at hs
    exact hs
  · intro x hs
    exact (spans_box (hspan _ hs)).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)) _)

#print axioms mixed_box
end Cyclic.Denom.Exact
end
