import OrdersPartnersVariableCatalog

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

def Row (L : ℕ) (P : Fin d → H → ℝ) (S : Finset (H → ℝ)) (c : Params k H) (y : ℝ) :=
  ∃ (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ),
    (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ (∀ w, f w ∈ S) ∧
    y = ∑ w, ((∑ i, (z w i:ℝ) * P i (slot w c)) + f w (slot w c))

lemma Row.weaken {v : ℝ} (h : Row L P A c v) (hs : A ⊆ S) :
    Row L P S c v := by
  obtain ⟨z,f,hz,hf,he⟩ := h
  exact ⟨z,f,hz,fun w => hs (hf w),he⟩

def signs (S : Finset (H → ℝ)) := insert 0 (S ∪ S.image Neg.neg)

lemma Catalog.signs (h : Catalog j L S) : Catalog j (L+2) (signs S) := by
  refine ⟨(card_insert_le _ _).trans ((Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add h.1 (card_image_le.trans h.1))) _).trans ?_),?_⟩
  · rw [pow_add]
    have := Nat.one_le_two_pow (n := L)
    omega
  intro g hg
  rcases mem_insert.mp hg with rfl|hg
  · exact NP.const _ _ _ 0
  rcases mem_union.mp hg with hg | hg
  · exact (h.2 _ hg).mono (by omega)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
  exact (h.2 f hf).neg.mono (by omega)

lemma abs_sign_mul (u : Word k) (z : ℤ) : |sign u * z| = |z| := by
  simp [sign,abs_mul,abs_pow]

omit [AddCommGroup H] in
lemma sign_mem {f : H → ℝ} (hf : f ∈ S) (w : Word k) :
    sign w • f ∈ signs S := by
  apply mem_insert_of_mem
  rcases neg_one_pow_eq_or ℤ w.card with hs | hs
  · rw [sign,hs,one_smul]
    exact mem_union_left _ hf
  rw [sign,hs,neg_one_smul]
  exact mem_union_right _ (mem_image_of_mem _ hf)

lemma scalar (f : H → ℝ) (a : Fin d → ℤ) (ha : ∀ i, |a i| ≤ (2:ℤ)^L)
    (hf : ∀ x, ∃ g ∈ S, f x - ev P a x = g x)
    (c : Params k H) (u : Word k) :
    Row L P (signs S) c (diff u f c) := by
  choose g hg he using hf
  let z := fun (w : Word k) i => if w ⊆ u then sign w * a i else 0
  let R := fun w => if w ⊆ u then sign w • g (slot w c) else 0
  refine ⟨z,R,?_,?_,?_⟩
  · intro w i
    dsimp only [z]
    split
    · rw [abs_sign_mul]; exact ha i
    rw [abs_zero]
    positivity
  · intro w
    dsimp only [R]
    split
    · exact sign_mem (hg _) _
    exact mem_insert_self _ _
  rw [diff,Moments.signed,← show univ.filter (fun w => w ⊆ u) = u.powerset by ext; simp,
    sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ⊆ u
  · have hx := sub_eq_iff_eq_add'.mp (he (slot w c))
    rw [if_pos hw,hx,smul_add]
    simp only [R,z,hw,if_true,Pi.smul_apply,ev,Finset.sum_apply,zsmul_eq_mul (α := ℝ),
      Int.cast_mul,sign,mul_sum,mul_assoc]
  simp [R,z,hw]

lemma low {e : ℕ} (hS : S.card ≤ 2^M) (P : Fin d → H → ℝ) (k L : ℕ) :
    ∃ A : Finset (H → ℝ), Catalog e (M+(L+2)*L+2) A ∧
      ∀ f ∈ S, Thick (npBalls H e L) L (IBox L P) f →
        ∀ (c : Params k H) (u : Word k), Row L P A c (diff u f c) := by
  let U := S.filter (Thick (npBalls H e L) L (IBox L P))
  have choose_row (f : H → ℝ) : ∃ a : Fin d → ℤ, (∀ i, |a i| ≤ (2:ℤ)^L) ∧
      (f ∈ U → (npBalls H e L).near L (f - ev P a)) := by
    by_cases hf : f ∈ U
    · obtain ⟨_,⟨a,ha,rfl⟩,hz⟩ := (mem_filter.mp hf).2
      exact ⟨a,fun i => int_bound (ha i),fun _ => hz⟩
    exact ⟨0,fun i => by simp,fun h => (hf h).elim⟩
  choose a ha he using choose_row
  let err := fun f => f - ev P (a f)
  have herr : ∀ g ∈ U.image err, (npBalls H e L).near L g := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact he f hf
  obtain ⟨T,ht,hg,hf⟩ := npBalls_candidates_bits herr (card_image_le.trans
    ((card_le_card (filter_subset _ _)).trans hS))
  have hT : Catalog e (M+(L+2)*L) T := by
    refine ⟨ht,fun g h => (hg g h).mono ?_⟩
    nlinarith
  refine ⟨signs T,hT.signs,?_⟩
  intro f hs hh c u
  exact scalar f (a f) (ha f) (hf _ (mem_image_of_mem err (mem_filter.mpr ⟨hs,hh⟩))) c u
#print axioms low

end Cyclic.Orders.Agreement.Variable
end
