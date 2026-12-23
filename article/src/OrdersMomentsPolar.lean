import OrdersMomentsHierarchy
import OrdersMomentsMain

/-! Finite polar differences at the origin. We use the positive-base
difference without any factorial in the denominator. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Propagate
namespace Reduce
variable {k e n L M : ℕ} {H : Type} [AddCommGroup H] {F D : Finset (H → ℝ)}

def pol (f : H → ℝ) (h : Fin e → H) := delta f h 0

lemma pol_eq (f : H → ℝ) (h : Fin e → H) : pol f h = Moments.diff univ f (h,0) := by
  rw [Moments.diff,Moments.signed_full]; rfl

lemma pol_zero (f : H → ℝ) : Moments.vanishes (pol (e := e) f) := by
  intro m i hi
  rw [pol_eq,← insert_erase (mem_univ i),Moments.diff_insert (notMem_erase _ _)]
  simp [hi]

lemma pol_symm (f : H → ℝ) : Moments.symm (pol (e := e) f) := by
  intro m r hr
  let p := Equiv.ofBijective r hr
  have hh : Moments.signed (univ.map p.toEmbedding) (fun t => f (slot t (m,0))) =
      Moments.signed univ (fun t => f (slot t (m ∘ r,0))) := by
    rw [Moments.signed_map]
    apply Moments.signed_congr
    intro u _
    simp only [Moments.slot_eq,sum_map,Function.comp_apply]
    rfl
  rw [map_univ_equiv] at hh
  rw [pol_eq,pol_eq]
  exact hh.symm

lemma pol_add (f : H → ℝ) (m : Fin e → H) (i : Fin e) (a b : H) :
    pol f (Function.update m i (a+b)) -
      (pol f (Function.update m i a) + pol f (Function.update m i b)) =
    -delta f (Fin.cons a (Function.update m i b)) 0 := by
  let c : Params e H := (Function.update m i a,0)
  have h := Moments.diff_split univ f i c b
  have hg : Moments.grow i c b = (Function.update m i (a+b),0) := by
    refine Prod.ext ?_ rfl
    ext j
    by_cases hj : j = i <;> simp [Moments.grow,c,Moments.pin,hj]
  have ht : Moments.tail i c b = (Function.update m i b,a) := by simp [Moments.tail,c]
  rw [Moments.Split,if_pos (mem_univ _),hg,ht] at h
  simp only [Moments.diff,Moments.signed_full,c] at h
  change pol f (Function.update m i (a+b)) =
    pol f (Function.update m i a) + delta f (Function.update m i b) a at h
  rw [h,delta_cons,zero_add]
  unfold pol
  abel

def allowance (e M : ℕ) (D : Finset (H → ℝ)) (S : Finset H) : Moments.Budget ℝ where
  holds n z := Span (generators e D S) (n*2^M) z
  zero := by rw [zero_mul]; exact .zero
  mono := fun h ha => ha.mono (Nat.mul_le_mul_right _ h)
  neg := fun ha => ha.neg
  add := by intro n m a b ha hb; rw [add_mul]; exact ha.add hb

lemma allowance_one {S : Finset H} {z : ℝ} :
    (allowance e M D S).holds 1 z ↔ N e M D S z := by
  simp only [allowance,N,one_mul]

lemma allowance_out {S : Finset H} {z : ℝ} {b : ℕ}
    (h : (allowance e M D S).holds n z) (hb : n ≤ 2^b) : N e (b+M) D S z :=
  Span.mono h (by rw [pow_add]; exact Nat.mul_le_mul_right _ hb)

lemma subsum_span {S : Finset H} {h : Fin e → H} (hh : ∀ i, Span S n (h i)) (u : Word e) :
    Span S (e*n) (∑ i ∈ u, h i) :=
  (Span.sum (fun i _ => hh i)).mono (Nat.mul_le_mul_right _ (by simpa using card_le_univ u))

lemma Controls.pol_additive {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    {S : Finset H} (hL : (e+1)*n ≤ 2^L)
    {m : Fin e → H} (hm : ∀ j, Span S n (m j)) (i : Fin e)
    {a b : H} (ha : Span S n a) (hb : Span S n b) :
    N (e-1) M D S (pol f (Function.update m i (a+b)) -
      (pol f (Function.update m i a) + pol f (Function.update m i b))) := by
  rw [pol_add]
  refine N.neg (hc _ hf (Fin.cons a (Function.update m i b),0) _ ?_)
  intro w
  have hu (j : Fin (e+1)) : Span S n ((Fin.cons a (Function.update m i b) : Fin (e+1) → H) j) := by
    cases j using Fin.cases with
    | zero => simpa using ha
    | succ j =>
      rw [Fin.cons_succ]
      by_cases hj : j = i
      · subst j; simpa using hb
      simpa [hj] using hm j
  exact (slot_span Span.zero hu w).mono (by simpa using hL)

lemma Controls.local_polar {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    {S : Finset H} {h : Fin e → H} (hh : ∀ i, Span S 1 (h i)) (hL : (e+1)*(e+1) ≤ 2^L) :
    Moments.localDefects (allowance (e-1) M D S) h (pol f) := by
  intro m hm i s j _
  apply allowance_one.mpr
  apply hc.pol_additive hf hL _ i ((hh j).mono (by omega)) ((subsum_span hh s).mono (by omega))
  intro l
  obtain ⟨u,hu⟩ := hm l
  rw [hu]
  exact (subsum_span hh u).mono (by omega)

end Reduce
#print axioms Reduce.Controls.local_polar
end Cyclic.Orders.Agreement
end
