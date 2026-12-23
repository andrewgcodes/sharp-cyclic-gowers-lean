import OrdersSeedBand

/-! A translated guarded cubic and a guarded quadratic
occupy different numbers of slots. Remember the sign of
the whole product for the complex reduction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


def Factors (M L : ℕ) (g : ZMod p → ℂ) : Prop :=
  ∃ (u v : ZMod p → ℂ) (a : ZMod p), Cubic.Guarded L u ∧ Quadratic M L v ∧
    ∀ x, g x = conj (u (a+x)) * v x

def Signed (M L : ℕ) (g : ZMod p → ℂ) : Prop :=
  Factors M L g ∨ Factors M L (fun x => conj (g x))

variable {g : ZMod p → ℂ}

lemma Factors.enlarge (h : Factors m n g) (hm : m ≤ A) (hn : n ≤ B) :
    Factors A B g := by
  obtain ⟨u,v,a,hu,hv,he⟩ := h
  exact ⟨u,v,a,hu.mono hn,hv.enlarge hm hn,he⟩

lemma Signed.enlarge (h : Signed m n g) (hm : m ≤ A) (hn : n ≤ B) :
    Signed A B g :=
  h.imp (fun hu => hu.enlarge hm hn) (fun hu => hu.enlarge hm hn)

lemma Factors.bounded (h : Factors m n g) : Bdd g := by
  obtain ⟨u,v,a,hu,hv,he⟩ := h
  intro x
  rw [he,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hu.1 _) (norm_nonneg _) (hv.1 _)

lemma Signed.bounded (h : Signed m n g) : Bdd g := by
  rcases h with h|h
  · exact h.bounded
  intro x
  simpa only [Complex.norm_conj] using h.bounded x

lemma Signed.conjugate (h : Signed m n g) : Signed m n (fun x => conj (g x)) := by
  rcases h with h|h
  · exact Or.inr (by simpa only [starRingEnd_self_apply] using h)
  exact Or.inl h

#print axioms Factors.enlarge
#print axioms Signed.enlarge
#print axioms Factors.bounded
#print axioms Signed.bounded
#print axioms Signed.conjugate

end Cyclic.Orders.Joint.Seed
end
