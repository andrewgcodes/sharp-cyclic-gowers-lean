import NetworkCompareTransfer

/-! # Comparing triples (Section 7.4)

On each fibre the independent anchor lemma applies directly to the sum of
the three maps. The difference of two sums of equal total cancels the
common row, so no preliminary subtraction of a reference map is needed.
The three short projections also give a uniform alphabet for every column
of every readout, as required when removing partner dependence. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

variable {W : Fin k → V} {T : H → Vec d}
variable [Module ℚ V] {P : H → Map d V}
variable {p q r s : H → V}

omit [AddCommGroup H] in
lemma cheap_result {C : Records.Forms (X d)} (hc : Cheap n K T C) :
    Short.Inexpensive (2^(resultBits n)) (K^16) (values (Short.rat ∘ T)) C :=
  Short.Inexpensive.mono hc (Nat.pow_le_pow_right (by decide) (form_result n)) le_rfl

theorem compare_explicit (hn : 2 ≤ n) (hd : d ≤ n) (hk : 2 ≤ K)
    (hF : len F ≤ K) (ha : Available K B F) (hS : size H / K ≤ num S)
    (hT : ∀ x, Small (2^n) (T x)) (hA : A.card ≤ 2^n)
    (hP : ∀ a, S a → BoundedColumns A (P a)) (h : Observed n K B S T P W) :
    ∃ (E : Triple H → Prop) (p q r s : H → V) (A₁ A₂ A₃ : H → Records.Forms (X d))
      (U : H → Fin (k+20*(d+1)*d) → V) (L : Finset V),
      1/K^18 ≤ pr E ∧ (∀ t, E t → Frame K B S p q r s t) ∧
      (∀ a, Short.Inexpensive (2^(resultBits n)) (K^16) (values (Short.rat ∘ T)) (A₁ a)) ∧
      (∀ a, Short.Inexpensive (2^(resultBits n)) (K^16) (values (Short.rat ∘ T)) (A₂ a)) ∧
      (∀ a, Short.Inexpensive (2^(resultBits n)) (K^16) (values (Short.rat ∘ T)) (A₃ a)) ∧
      (∀ s v M, Box M W v → Box M (U s) v) ∧ L.card ≤ 2^(resultBits n) ∧
      ∀ t, E t → Split (resultBits n) L (U (total t)) (sumMap P t)
        (A₁ t.1) (A₂ t.2.1) (A₃ t.2.2) := by
  obtain ⟨U,E,u,p,q,r,s,p',q',r',hw,hE,hf,hf',hs,ht⟩ :=
    compare_pairs hn hd hk hF ha hS P W
  obtain ⟨A₁,A₂,A₃,h₁,h₂,h₃,hv⟩ := verify_triples hn hd hk hT h hE hf hf' hs
  refine ⟨E,p,q,r,s,A₁,A₂,A₃,U,readoutAlphabet n A,
    hE,hf,fun a => cheap_result (h₁ a),fun a => cheap_result (h₂ a),
    fun a => cheap_result (h₃ a),hw,alphabet_size hn hA,?_⟩
  intro t he
  exact project hn hd (sum_columns hP (hf t he).1) (h₁ _).1 (h₂ _).1 (h₃ _).1 (hv t he) (ht t he)

/-- All bounds are absolute powers. Only the size of the retained family
and the control costs involve the density parameter K. -/
theorem compare : ∃ C : ℕ, ∀ {H V : Type} [AddCommGroup V] [AddCommGroup H]
    [Fintype H] [Module ℚ V] {n d k : ℕ} {K : ℝ}, 2 ≤ n → d ≤ n → k ≤ n → 2 ≤ K →
    ∀ (B : H → H → V) (F : Finset (H → V)) (S : H → Prop)
      (W : Fin k → V) (T : H → Vec d) (P : H → Map d V) (A : Finset V),
      len F ≤ K → (∀ a b, ∃ p ∈ F, Match K B p a b) → size H/K ≤ num S →
      (∀ x, Small (2^n) (T x)) → A.card ≤ 2^n →
      (∀ a, S a → BoundedColumns A (P a)) → Observed n K B S T P W →
    ∃ (E : Triple H → Prop) (p q r s : H → V) (A₁ A₂ A₃ : H → Records.Forms (X d))
      (U : H → Fin (k+20*(d+1)*d) → V) (L : Finset V),
      1/K^18 ≤ pr E ∧ (∀ t, E t → Frame K B S p q r s t) ∧
      (∀ a, Short.Inexpensive (2^(n^C)) (K^16) (values (Short.rat ∘ T)) (A₁ a)) ∧
      (∀ a, Short.Inexpensive (2^(n^C)) (K^16) (values (Short.rat ∘ T)) (A₂ a)) ∧
      (∀ a, Short.Inexpensive (2^(n^C)) (K^16) (values (Short.rat ∘ T)) (A₃ a)) ∧
      (∀ s v M, Box M W v → Box M (U s) v) ∧ L.card ≤ 2^(n^C) ∧
      ∀ t, E t → Split (n^C) L (U (total t)) (sumMap P t)
        (A₁ t.1) (A₂ t.2.1) (A₃ t.2.2) := by
  refine ⟨81*10*5*60*9*60,?_⟩
  intro H V _ _ _ _ n d k K hn hd _ hk B F S W T P A hF ha hS hT hA hP h
  have he : n^(81*10*5*60*9*60) = resultBits n := by
    simp only [pow_mul,resultBits,anchorBits,testBits,formBits]
  rw [he]
  exact compare_explicit hn hd hk hF ha hS hT hA hP h

#print axioms compare_explicit
#print axioms compare

end Compare
end Cyclic.Network
end
