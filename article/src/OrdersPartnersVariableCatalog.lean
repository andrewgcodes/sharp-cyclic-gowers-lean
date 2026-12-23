import OrdersPartnersVariableDefs
import OrdersMomentsWeights

noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Coefficients Denom.Exact Propagate
open Cube (pr values)
open Moments (sign diff face)
variable {H : Type} [AddCommGroup H] {k j L M N d a b : ℕ}
    {P : Fin d → H → ℝ} {S A : Finset (H → ℝ)} {c : Params k H}

def Catalog (j L : ℕ) (A : Finset (H → ℝ)) :=
  A.card ≤ 2^L ∧ ∀ f ∈ A, NP j L f

lemma Catalog.mono (h : Catalog j L A) (hl : L ≤ M) : Catalog j M A :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hl),fun f hf => (h.2 f hf).mono hl⟩

lemma Catalog.union (h : Catalog j L S) (g : Catalog j M A) : Catalog j (L+M+1) (S ∪ A) := by
  refine ⟨(card_union_le _ _).trans ?_,?_⟩
  · rw [pow_succ,mul_two]
    exact Nat.add_le_add (h.mono (Nat.le_add_right L M)).1 (g.mono (Nat.le_add_left M L)).1
  intro f hf
  rcases mem_union.mp hf with hs|ha
  · exact (h.2 f hs).mono (by omega)
  exact (g.2 f ha).mono (by omega)

lemma word_card (k : ℕ) : Fintype.card (Word k) = 2^k := by simp [Word]

def size (k L : ℕ) := k+(L*2^k+L*2^k)

lemma size_rate (k : ℕ) : Rate (size k) :=
  let h := Rate.self.mul (Rate.const (2^k))
  (Rate.const k).add (h.add h)

def residue (F : Params k H → Word k → H → ℝ) (T : H → H → ℝ)
    (u : Word k) (x : Params k H) : H → ℝ := moment F u x - face u T x

lemma source_value {X Y : Type} [Fintype X] {f : X → Y} {v : Y} (hv : v ∈ values f) :
    ∃ x, f x = v := by
  obtain ⟨x,_,hx⟩ := mem_image.mp hv
  exact ⟨x,hx⟩

lemma catalog [Fintype H] (F : Params k H → Word k → H → ℝ) (T : H → H → ℝ)
    (hS : Catalog j L S) (hF : ∀ c w, F c w ∈ S)
    (ht : (values T).card ≤ 2^L) (hT : ∀ x, NP j L (T x)) :
    Catalog j (size k L) (values (Function.uncurry (residue F T))) := by
  constructor
  · let I := Word k × (Word k → ↥S) × (Word k → ↥(values T))
    let R : I → H → ℝ := fun p =>
      Moments.moment p.1 (fun w => (p.2.1 w).val) -
      Moments.moment p.1 (fun w => sign w • (p.2.2 w).val)
    have hsub : values (Function.uncurry (residue F T)) ⊆ univ.image R := by
      rintro f hf
      obtain ⟨⟨u,x⟩,rfl⟩ := source_value hf
      refine mem_image.mpr ⟨(u,fun w => ⟨F x w,hF x w⟩,
        fun w => ⟨T (slot w x),Cube.value_mem _ _⟩),mem_univ _,?_⟩
      change Moments.moment u (F x) - Moments.moment u (fun w => sign w • T (slot w x)) =
        moment F u x - face u T x
      rw [Moments.moment_face,Moments.moment,sum_filter]
      rfl
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp only [I,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,word_card,size,
      pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hS.1 _)
      (Nat.pow_le_pow_left ht _))
  intro f hf
  obtain ⟨⟨u,x⟩,rfl⟩ := source_value hf
  have hv : NP j (2^k*L) (face u T x) := by
    rw [← Moments.moment_face,Moments.moment,sum_filter,← word_card k]
    apply NP.sum_fun
    intro w
    split
    · exact (hT _).zsmul _
    exact NP.const H j L 0
  have hz := (NP.of_moment (F := F) (fun c w => hS.2 _ (hF c w)) u x).sub hv
  exact hz.mono (by unfold size; rw [mul_comm (2^k)]; omega)

#print axioms catalog

end Cyclic.Orders.Agreement.Variable
end
