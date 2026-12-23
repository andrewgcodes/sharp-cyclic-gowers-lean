import OrdersPartnersAlphabetDefs
import OrdersCoefficientsUses
import OrdersCoefficientsOne
import OrdersCoefficientsNet

noncomputable section
namespace Cyclic.Orders.Agreement.Alphabet
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Coefficients Denom.Exact Counting
open Cube (defect values pr)
variable {X H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {t n m a b d r j k c : ℕ} {B : Balls V} {A D : Finset V} {P : Fin d → V}

def Fits (B : Balls V) (t m : ℕ) (P : Fin d → V) := Thick B (m*t) (RBox m P)

def Tags (J : ℕ) (Q : V → Prop) (f : X → V) :=
  ∃ S : Finset V, S.card ≤ J ∧ ∀ x, ∃ y ∈ S, Q (f x-y)

def Covered (B : Balls V) (t m J : ℕ) (A : Finset V) (f : X → V) :=
  ∃ P : Fin m → V, (∀ i, P i ∈ A) ∧ Tags J (Fits B t m P) f

def Partial (B : Balls V) (t : ℕ) (D : Finset V) (f : (Fin r → H) → V) :=
  ∀ i : Fin r, ∀ x : Fin r → H, ∀ a b : H,
    ∃ z ∈ D, B.near t (defect (fun u => f (Function.update x i u)) a b - z)

def Statement (r : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m t : ℕ}, 2 ≤ n → n ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
    ∀ (B : Balls V), Short.Lift.Stable B →
    ∀ (D : Finset V), D.card ≤ 2^n → ∀ A : Finset V, A.card ≤ 2^m →
    ∀ (f : (Fin r → H) → V), (∀ x, f x ∈ A) → Partial B t D f →
    Covered B t (m^C) (2^(C*n)) A f

lemma Fits.mono {x : V} (h : Fits B t a P x) (ha : a ≤ b) : Fits B t b P x :=
  Thick.mono h (Nat.mul_le_mul_right _ ha) (fun _ h' => h'.mono ha)

lemma fits_near {x : V} (h : B.near t x) (ha : 1 ≤ a) (P : Fin d → V) :
    Fits B t a P x :=
  ⟨0,RBox.zero _ _,by rw [sub_zero]; exact B.mono (Nat.le_mul_of_pos_left _ ha) h⟩

lemma Fits.small {x : V} (h : Fits B t m P x) : (combined B (m*t) m P).near 1 x :=
  to_combined h

lemma fits_large {x : V} (h : (combined B (a*t) a P).near b x) :
    Fits B t ((a+1)*b) P x := by
  refine (from_combined h).mono ?_ (fun _ h' => h')
  rw [← mul_assoc,mul_comm b]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ a))

lemma pad {f : X → V} [Nonempty X] (hf : ∀ x, f x ∈ A)
    (hp : ∀ i, P i ∈ A) (hd : d ≤ m) (h : Tags j (Fits B t a P) f) (ha : a ≤ m) (hj : j ≤ k) :
    Covered B t m k A f := by
  let e : Fin d ↪ Fin m := Fin.castLEEmb hd
  let U := Function.extend e P (fun _ => f (Classical.arbitrary X))
  have he (i) : U (e i) = P i := e.injective.extend_apply _ _ _
  obtain ⟨S,hs,h⟩ := h
  refine ⟨U,?_,S,hs.trans hj,?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [he]
      exact hp _
    · rw [show U i = _ from Function.extend_apply' _ _ _ hi]
      exact hf _
  intro x
  obtain ⟨y,hy,hxy⟩ := h x
  exact ⟨y,hy,Thick.mono hxy (Nat.mul_le_mul_right _ ha)
    (fun _ hv => Short.box_embed e he (hv.mono ha))⟩

lemma tags_recenter [Fintype X] [Nonempty X] {f : X → V} (h : Tags j (Fits B t a P) f) :
    ∃ T : X → V, (∀ x, T x ∈ values f) ∧ (values T).card ≤ j ∧
      ∀ x, Fits B t ((a+1)*2) P (f x - T x) := by
  obtain ⟨S,hs,h⟩ := h
  choose u hu ht using h
  have hrep (y : V) : ∃ x, y ∈ Set.range u → u x = y := by
    by_cases h : y ∈ Set.range u
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,fun _ => rfl⟩
    exact ⟨Classical.arbitrary X,fun hy => (h hy).elim⟩
  choose v hv using hrep
  refine ⟨fun x => f (v (u x)),fun _ => Cube.value_mem _ _,?_,?_⟩
  · exact (card_le_card (show values _ ⊆ S.image (fun y => f (v y)) from
      image_subset_iff.mpr fun x _ => mem_image_of_mem _ (hu x))).trans (card_image_le.trans hs)
  intro x
  have hvx := (ht (v (u x))).small
  rw [hv _ (Set.mem_range_self x)] at hvx
  exact fits_large ((combined B (a*t) a P).join (ht x).small ((combined B (a*t) a P).symm hvx))

lemma split_dense (S : H → Prop) (h : 1/2 < pr S) (x : H) :
    ∃ y z, y+z=x ∧ S y ∧ S z := by
  by_contra he
  have hs : pr S ≤ pr (fun y => ¬ S (x-y)) :=
    Cube.pr_mono (fun y hy hz => he ⟨y,x-y,by abel,hy,hz⟩)
  rw [Cube.pr_not,Cube.pr_sub] at hs
  linarith

lemma split_pairs (E : H × H → Prop) (hE : num E ≤ size H ^ 2 / 20) (x : H) :
    ∃ y z, y+z=x ∧ (∃ w, ¬E (y,w)) ∧ ∃ w, ¬ E (z,w) := by
  apply split_dense (fun y => ∃ w, ¬ E (y,w)) _ x
  have hp : pr E ≤ 1/20 := by rw [Cube.pr_le,size_prod,← sq]; linarith
  apply lt_of_lt_of_le (b := pr (fun z => ¬ E z))
  · rw [Cube.pr_not]; linarith
  have hm := Cube.pr_pad (fun y => ∃ w, ¬E (y,w)) H
  rw [← hm]
  exact Cube.pr_mono (fun z hz => ⟨z.2,hz⟩)

end Cyclic.Orders.Agreement.Alphabet
end
