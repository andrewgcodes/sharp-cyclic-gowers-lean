import OrdersMomentsIndex

/-! Arbitrary-order row extraction after a fixed discrepancy has propagated.
The assumptions involve only the original split polynomial and the
additive defects of the polarizations on the increment subsums. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e n : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

lemma Budget.nsmul (Q : Budget A) {a : A} (h : Q.holds n a) (m : ℕ) :
    Q.holds (m*n) (m • a) := by
  induction m with
  | zero => simpa using Q.zero
  | succ m ih =>
    rw [add_mul,one_mul,add_nsmul,one_smul]
    exact Q.add ih h

def weakCost (k e n : ℕ) := e.factorial * extractCost e ((e+1)^(k+1)) n

def polarValue (e : ℕ) (i : Fin k) (F : Row d → (Fin e → H) → A)
    (p l r : Multi k → Row d) (y : Option (Option (Fin k)) → H) :=
  ∑ z : Index e i, F (z.row p l r) (y ∘ z.word)

lemma isolate_coeff (Q : Budget A) (he : 0 < e)
    (F : Row d → (Fin e → H) → A) (p l r : Multi k → Row d)
    (i : Fin k) (h : Fin e → H)
    (hz : ∀ z : Index e i, vanishes (F (z.row p l r)))
    (hs : ∀ z : Index e i, symm (F (z.row p l r)))
    (hb : ∀ z : Index e i, localDefects Q h (F (z.row p l r))) (tag : A)
    (hp : ∀ (z : Index e i) t,
      Q.holds n (polarValue e i F p l r (inputs z.word h t) - tag)) (z : Index e i) :
    Q.holds (weakCost k e n) (e.factorial • F (z.row p l r) h) := by
  have h₁ := isolate Q he Index.word Index.word_injective
    (fun z : Index e i => F (z.row p l r)) hz hs z h hb tag (hp z)
  rw [Index.word_profile] at h₁
  obtain ⟨m,hm⟩ := z.scale_dvd
  have hle : m ≤ e.factorial := (Nat.le_mul_of_pos_left _ z.scale_pos).trans_eq hm.symm
  have hcost : extractCost e (Fintype.card (Index e i)) n ≤ extractCost e ((e+1)^(k+1)) n :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ Index.card_le) _)
  have hh := Q.mono (Nat.mul_le_mul hle hcost) (Q.nsmul h₁ m)
  unfold Index.scale at hm
  rw [smul_smul,mul_comm m,← hm] at hh
  exact hh

def Propagated (Q : Budget A) (n : ℕ) (F : Row d → (Fin e → H) → A)
    (a : Params k H → Multi k → Row d) (G : Fin k → Params k H → H → Prop)
    (h : Fin e → H) :=
  ∀ i c b, G i c b → ∃ tag, ∀ (z : Index e i) t,
    Q.holds n (polarValue e i F (a (grow i c b)) (a c) (a (tail i c b)) (inputs z.word h t) - tag)

theorem weak_rows (Q : Budget A) (he : 0 < e) {F : Row d → (Fin e → H) → A}
    {a : Params k H → Multi k → Row d} {G : Fin k → Params k H → H → Prop}
    {h : Fin e → H} (hp : Propagated Q n F a G h)
    (hf : ∀ w ∈ Rows e a G, vanishes (F w) ∧ symm (F w) ∧ localDefects Q h (F w))
    (w : Row d) (hw : w ∈ Rows e a G) :
    Q.holds (weakCost k e n) (e.factorial • F w h) := by
  obtain ⟨i,c,b,hg,α,hα,t,ht,rfl⟩ := hw
  obtain ⟨tag,hp'⟩ := hp i c b hg
  have good (z : Index e i) := hf (z.row (a (grow i c b)) (a c) (a (tail i c b)))
    ⟨i,c,b,hg,z.α,z.hα,z.b,z.hb,rfl⟩
  exact isolate_coeff Q he F _ _ _ i h (fun z => (good z).1) (fun z => (good z).2.1)
    (fun z => (good z).2.2) tag hp' ⟨α,t,hα,ht⟩

#print axioms weak_rows
end Cyclic.Orders.Moments
end
