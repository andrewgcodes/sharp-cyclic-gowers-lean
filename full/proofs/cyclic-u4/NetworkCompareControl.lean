import NetworkCompareUnary
import ShortControl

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

def formBits (n : ℕ) := (n^81)^10
def testBits (n : ℕ) := (formBits n)^5
def anchorBits (n : ℕ) := ((testBits n)^60)^9
def resultBits (n : ℕ) := (anchorBits n)^60

lemma le_form (n : ℕ) : n ≤ formBits n :=
  (Nat.le_self_pow (by decide : 81 ≠ 0) n).trans (Nat.le_self_pow (by decide : 10 ≠ 0) _)
lemma form_test (n : ℕ) : formBits n ≤ testBits n := Nat.le_self_pow (by decide : 5 ≠ 0) _
lemma test_anchor (n : ℕ) : testBits n ≤ anchorBits n :=
  (Nat.le_self_pow (by decide : 60 ≠ 0) _).trans (Nat.le_self_pow (by decide : 9 ≠ 0) _)
lemma anchor_result (n : ℕ) : anchorBits n ≤ resultBits n := Nat.le_self_pow (by decide : 60 ≠ 0) _
lemma form_result (n : ℕ) : formBits n ≤ resultBits n :=
  (form_test n).trans ((test_anchor n).trans (anchor_result n))

def Cheap (n : ℕ) (K : ℝ) (T : H → Vec d) (A : Records.Forms (X d)) :=
  Short.Inexpensive (2^(formBits n)) (K^16) (values (Short.rat ∘ T)) A

def Tests (n : ℕ) (W : Fin k → V) (D : Map d V) (A : Records.Forms (X d)) :=
  ∀ z ∈ A.dualCoannihilator, Short.SmallVec (2^(testBits n)) z →
    Box (2^((testBits n)^60)) W (D z)

def Verified (n : ℕ) (W : Fin k → V) (D : Map d V) (A : Records.Forms (X d)) :=
  ∀ z ∈ A.dualCoannihilator, Short.SmallVec (2^(testBits n)) z →
    Box (2^(anchorBits n)) W (D z)

omit [AddCommGroup H] in
lemma take_controls (hn : 2 ≤ n) (hd : d ≤ n) (hk : 2 ≤ K)
    (hT : ∀ x, Small (2^n) (T x)) (D : H → Map d V) (i : Triple H → H)
    (h : ∀ t, E t → TagsMap (n^81) (K^16) W T (D (i t))) :
    ∃ A : H → Records.Forms (X d), (∀ a, Cheap n K T (A a)) ∧
      ∀ t, E t → Tests n W (D (i t)) (A (i t)) := by
  have hs : n ≤ n^81 := Nat.le_self_pow (by decide) n
  have hm : n^81 ≤ testBits n := (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (form_test n)
  have ht (x : H) : Small (2^(n^81)) (T x) :=
    fun j => (hT x j).trans (Nat.pow_le_pow_right (by decide) hs)
  have he (a : H) : ∃ A, Cheap n K T A ∧
      ∀ t, E t → i t = a → Tests n W (D a) A := by
    by_cases h' : ∃ t, E t ∧ i t = a
    · obtain ⟨t,he,rfl⟩ := h'
      obtain ⟨A,hA,hc⟩ := Short.control (hn.trans hs) (hd.trans hs) T ht (D (i t)) W (h _ he)
      exact ⟨A,hA,fun _ _ _ => hc _ hm⟩
    · exact ⟨⊥,Short.Inexpensive.bot (one_le_pow₀ (show 1 ≤ K by linarith)),
        fun t ht e => (h' ⟨t,ht,e⟩).elim⟩
  choose A h₁ h₂ using he
  exact ⟨A,h₁,fun t ht => h₂ _ t ht rfl⟩

lemma verify_sum (hn : 2 ≤ n) {D₁ D₂ D₃ : Map d V} {A₁ A₂ A₃ : Records.Forms (X d)}
    (h₁ : Tests n W D₁ A₁) (h₂ : Tests n W D₂ A₂) (h₃ : Tests n W D₃ A₃) :
    Verified n W (D₁+D₂+D₃) (A₁ ⊔ A₂ ⊔ A₃) := by
  intro z hz hs
  rw [Submodule.dualCoannihilator_sup_eq,Submodule.dualCoannihilator_sup_eq] at hz
  have h : 2 ≤ (testBits n)^60 :=
    ((hn.trans (le_form n)).trans (form_test n)).trans (Nat.le_self_pow (by decide) _)
  have h' : (testBits n)^60 ≤ ((testBits n)^60)^3 := Nat.le_self_pow (by decide) _
  have h₁₂ := Short.box_add_bits h (h₁ _ hz.1.1 hs) (h₂ _ hz.1.2 hs)
  have hh := Short.box_add_bits (h.trans h') h₁₂ (Short.box_bits_mono (h₃ _ hz.2 hs) h')
  rw [← pow_mul _ 3 3] at hh
  exact hh

theorem verify_triples (hn : 2 ≤ n) (hd : d ≤ n) (hk : 2 ≤ K)
    (hT : ∀ x, Small (2^n) (T x)) (h : Observed n K B S T P W)
    {u : H × H} {p' q' r' : H → V}
    (hE : 1/K^18 ≤ pr E)
    (hf : ∀ t, E t → Frame K B S p q r s t)
    (hf' : ∀ t, E t → Frame K B S p q r s (shift u t))
    (hs : ∀ t, E t → Shifts K B u p' q' r' t) :
    ∃ A₁ A₂ A₃ : H → Records.Forms (X d),
      (∀ a, Cheap n K T (A₁ a)) ∧ (∀ a, Cheap n K T (A₂ a)) ∧ (∀ a, Cheap n K T (A₃ a)) ∧
      ∀ t, E t → Verified n W (sumMap P t - sumMap P (shift u t))
        (A₁ t.1 ⊔ A₂ t.2.1 ⊔ A₃ t.2.2) := by
  obtain ⟨D₁,D₂,D₃,hD⟩ := separate hn hk h hE hf hf' hs
  obtain ⟨A₁,h₁,t₁⟩ := take_controls (E := E) (W := W) hn hd hk hT D₁ (fun t => t.1)
    (fun t ht => (hD t ht).2.1)
  obtain ⟨A₂,h₂,t₂⟩ := take_controls (E := E) (W := W) hn hd hk hT D₂ (fun t => t.2.1)
    (fun t ht => (hD t ht).2.2.1)
  obtain ⟨A₃,h₃,t₃⟩ := take_controls (E := E) (W := W) hn hd hk hT D₃ (fun t => t.2.2)
    (fun t ht => (hD t ht).2.2.2)
  refine ⟨A₁,A₂,A₃,h₁,h₂,h₃,?_⟩
  intro t ht
  rw [(hD _ ht).1]
  exact verify_sum hn (t₁ t ht) (t₂ t ht) (t₃ t ht)

#print axioms verify_triples

end Compare
end Cyclic.Network
end
