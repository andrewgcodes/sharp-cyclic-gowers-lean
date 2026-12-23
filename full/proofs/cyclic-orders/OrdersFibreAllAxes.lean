import OrdersFibreFirst
import OrdersFibreAtom

/-! Control a defect in any other axis by applying the atom lemma
in the first variable. Its atom is obtained from the full alphabet
of sourced values, so the denominator is uniform over all rows. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

open Cube (defect)
variable {r L a : ℕ} {P : Fin k → V} {F U : (Fin r → H) → V}

def mixed (F : (Fin r → H) → V) (h j : Fin r) (x : Fin r → H) (u v w : H) :=
  defect (line F j (Function.update x h w)) u v

def three (L : ℕ) := L+L+1+L+1

omit [Module ℚ V] in
lemma mixed_close {h j : Fin r} (hj : h ≠ j)
    (he : ∀ x u v, Close B P L (defect (line F h x) u v))
    (x : Fin r → H) (u v a b : H) :
    Close B P (three L) (defect (mixed F h j x u v) a b) := by
  let d := fun z => defect (line F h (Function.update x j z)) a b
  have he' : defect (mixed F h j x u v) a b = d u + d v - d (u+v) := by
    simp only [mixed,defect,line,d,Function.update_comm hj]
    abel
  rw [he']
  exact ((he _ _ _).add (he _ _ _)).sub (he _ _ _)

omit [Module ℚ V] in
lemma defect_source (hf : Partial B D F) (hu : ∀ x, Uses L D (U x))
    (j : Fin r) (x : Fin r → H) (u v : H) :
    ∃ y, Uses (1+three L+1) D y ∧ B.near 1 (defect (line (F-U) j x) u v - y) := by
  obtain ⟨y,hy,he⟩ := hf j x u v
  have hd : Uses (three L) D (defect (line U j x) u v) :=
    ((hu _).add (hu _)).sub (hu _)
  refine ⟨_,(Uses.mem hy).sub hd,?_⟩
  convert he using 1
  simp only [line,Pi.sub_apply,defect]
  abel

def tags (L : ℕ) := (1+three L+1+1)^17

variable [Fintype H]
lemma mixed_atom (hf : Partial B D F) (hu : ∀ x, Uses L D (U x))
    (hD : D.card ≤ 2^L) (h j : Fin r) (x : Fin r → H) (u v : H) :
    ∃ g : H → V, cnt g ≤ 2^(tags L) ∧
      ∀ y, B.near 1 (mixed (F-U) h j x u v y - g y) := by
  choose g hg he using fun y => defect_source hf hu j (Function.update x h y) u v
  have hl : L ≤ 1+three L+1 := by unfold three; omega
  obtain ⟨S,hS,hs⟩ := Uses.alphabet (by omega : 2 ≤ 1+three L+1)
    (hD.trans (Nat.pow_le_pow_right (by decide) hl))
  exact ⟨g,(card_values _ S (fun x => hs _ (hg x))).trans hS,he⟩

def allCost (L : ℕ) := L + (tags L)^50 + atomCost (three L) 1 ((tags L)^50)

def All (B : Balls V) (D : Finset V) (F : (Fin r → H) → V) (L : ℕ) :=
  ∃ (k : ℕ) (P : Fin k → V) (U : (Fin r → H) → V), k ≤ L ∧
    (∀ i, Uses L D (P i)) ∧ (∀ x, Uses L D (U x)) ∧
    ∀ j x u v, Close B P L (defect (line (F-U) j x) u v)

theorem extend_axes (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hB : Short.Lift.Stable B) (hlarge : 2^((tags L)^50) ≤ p)
    (hD : D.card ≤ 2^L) (hf : Partial B D F)
    {h : Fin r} (hfirst : First B D F h L) : All B D F (allCost L) := by
  obtain ⟨k,P,U,hk,hP,hU,he⟩ := hfirst
  have hs : 2 ≤ tags L :=
    (show 2 ≤ 1+three L+1+1 by omega).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨a,ha,ha',hdiv⟩ := Short.Lift.choose_divisors hs
  have ht : L + (tags L)^50 ≤ allCost L := Nat.le_add_right _ _
  have ht' := (Nat.le_add_right _ _).trans ht
  refine ⟨k,fun i => (a:ℚ)⁻¹ • P i,U,hk.trans ht',
    fun i => ((hP i).div ha ha'.le).mono ht,fun x => (hU x).mono ht',?_⟩
  intro j x u v
  apply Close.unscale _ hB ha
  by_cases hj : h = j
  · subst j
    exact ((he x u v).multiple hB ha'.le).mono ht
  obtain ⟨g,hg,he'⟩ := mixed_atom hf hU hD h j x u v
  have ha'' := atom hp hann hB (mixed_close hj he x u v) hs ha' (ha'.trans_le hlarge)
    hdiv g hg he' (x h)
  rw [mixed,Function.update_eq_self] at ha''
  exact ha''.mono (Nat.le_add_left _ _)

lemma all_growth {u : ℕ → ℕ} (hu : Growth u) : Growth (fun n => allCost (u n)) := by
  have h₁ := Growth.const 1
  have h₃ := (((hu.add hu).add h₁).add hu).add h₁
  have ht := ((((h₁.add h₃).add h₁).add h₁).pow 17).pow 50
  exact (hu.add ht).add (atom_growth h₃ h₁ ht)

theorem all_axes (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ N : ℕ,
      ∀ {p e : ℕ} [Fact (Nat.Prime p)], N ≤ p →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
      (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Short.Lift.Stable B →
      ∀ (D : Finset V), D.card ≤ 2^n → ∀ F : (Fin r → H) → V, Partial B D F →
      All B D F (n^C) := by
  obtain ⟨R,hR,hr'⟩ := first_axis r hr
  obtain ⟨C,hC⟩ := all_growth (Growth.base.pow R)
  refine ⟨C+1,by omega,fun n hn => ?_⟩
  obtain ⟨N,hN⟩ := hr' n hn
  refine ⟨max N (2^((tags (n^R))^50)),?_⟩
  intro p e hp hlarge H V _ _ _ _ hann B hB D hD F hf
  have hl : n ≤ n^R := le_self_pow₀ (by omega) (by omega)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  have hh := hN h₁ hann B hB D hD F hf ⟨0,hr⟩
  obtain ⟨k,P,U,hk,hP,hU,he⟩ := extend_axes hp.out hann hB h₂
    (hD.trans (Nat.pow_le_pow_right (by decide) hl)) hf hh
  have hu := (hC n hn).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))
  exact ⟨k,P,U,hk.trans hu,fun i => (hP i).mono hu,fun x => (hU x).mono hu,
    fun i x a b => (he i x a b).mono hu⟩

#print axioms extend_axes
#print axioms all_axes
end Coarse
end Cyclic.Orders.Agreement
end
