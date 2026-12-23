import OrdersCoefficientsDefs
import NetworkCommonAlphabet

/-! Provenance of short lists and common moderate evaluation alphabets. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Denom.Exact
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {a b d e : ℕ}
variable {A S : Finset V} {x y : V}

lemma Uses.mono (hx : Uses a A x) (hab : a ≤ b) : Uses b A x := by
  obtain ⟨d,hd,P,hP,h⟩ := hx
  exact ⟨d,hd.trans hab,P,hP,h.mono hab⟩

lemma Uses.subset (hx : Uses a A x) (h : A ⊆ S) : Uses a S x := by
  obtain ⟨d,hd,P,hP,hx⟩ := hx
  exact ⟨d,hd,P,fun i => h (hP i),hx⟩

lemma Uses.zero (A : Finset V) (a : ℕ) : Uses a A 0 :=
  ⟨0,Nat.zero_le _,Fin.elim0,fun i => Fin.elim0 i,RBox.zero _ _⟩

lemma Uses.of_mem (ha : 1 ≤ a) (hx : x ∈ A) : Uses a A x :=
  ⟨1,ha,fun _ => x,fun _ => hx,(IBox.one _ _).rational⟩

lemma Uses.neg (hx : Uses a A x) : Uses a A (-x) := by
  obtain ⟨d,hd,P,hP,h⟩ := hx
  exact ⟨d,hd,P,hP,h.neg⟩

lemma Uses.add (hx : Uses a A x) (hy : Uses b A y) : Uses (a+b+1) A (x+y) := by
  obtain ⟨d,hd,P,hP,hx⟩ := hx
  obtain ⟨e,he,U,hU,hy⟩ := hy
  have hr : RBox b (Fin.append P U) y :=
    Short.box_embed (Fin.natAddEmb d) (fun i => Fin.append_right P U i) hy
  refine ⟨d+e,by omega,_,?_,(hx.left U).add hr⟩
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hP i
  | right i => rw [Fin.append_right]; exact hU i

lemma Uses.sub (hx : Uses a A x) (hy : Uses b A y) : Uses (a+b+1) A (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Uses.pad (hx : Uses a A x) (ha : A.Nonempty) :
    ∃ P : Fin a → V, (∀ i, P i ∈ A) ∧ RBox a P x := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨d,hd,P,hp,hx⟩ := hx
  let e : Fin d ↪ Fin a := Fin.castLEEmb hd
  let U := Function.extend e P (fun _ => v)
  have he (i) : U (e i) = P i := e.injective.extend_apply _ _ _
  refine ⟨U,?_,Short.box_embed e he hx⟩
  intro i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [he]; exact hp _
  · rw [show U i = v from Function.extend_apply' _ _ _ h]
    exact hv

variable [Module ℚ V]

lemma Uses.empty (h : Uses a (∅ : Finset V) x) : x = 0 := by
  obtain ⟨d,_,P,hP,D,z,hD,_,_,he⟩ := h
  have hz : ev P z = 0 := sum_eq_zero fun i _ => (notMem_empty _ (hP i)).elim
  rw [hz,← Nat.cast_smul_eq_nsmul ℚ] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

lemma Uses.combo (ha : 2 ≤ a) (hd : d ≤ a) {w : Fin d → ℚ} (hw : Short.SmallVec (2^a) w)
    {f : Fin d → V} (hf : ∀ i, Uses a A (f i)) : Uses (a^5) A (∑ i, w i • f i) := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    simp only [fun i => (hf i).empty,smul_zero,sum_const_zero]
    exact Uses.zero _ _
  choose P hp he using fun i => (hf i).pad h
  have hl : d*a ≤ a^5 :=
    (Nat.mul_le_mul_right _ hd).trans ((sq a).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  exact ⟨_,hl,flatten P,fun _ => hp _ _,Short.box_combo_bits ha hd hw
    (fun i => (he i).flatten i)⟩

lemma Uses.alphabet_aux {n : ℕ} (ha : 2 ≤ n) (hA : (insert 0 A).card ≤ 2^n) :
    ∃ S : Finset V, S.card ≤ 2^(n^17) ∧ ∀ x, Uses n A x → x ∈ S := by
  let U := insert 0 A
  have hm : 2^n ≤ Network.Common.minor n :=
    Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  refine ⟨Network.Common.columns U n,Network.Common.columns_bound hA ha,?_⟩
  intro v hx
  obtain ⟨d,hd,P,hP,D,z,hD,hb,hz,he⟩ := hx
  have hp (i) : P i ∈ U-U := mem_sub.mpr
    ⟨P i,mem_insert_of_mem (hP i),0,mem_insert_self _ _,sub_zero _⟩
  have h := Network.Common.comb_mem (A := U) (n := n) hd z
    (fun i => (hz i).trans hm) P hp
  have hv := Network.Common.col_mem (A := U) (n := n) (hb.trans hm) h
  change (D:ℚ)⁻¹ • ev P z ∈ _ at hv
  rwa [← he,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity : (D:ℚ) ≠ 0)] at hv

lemma Uses.alphabet (ha : 2 ≤ a) (hA : A.card ≤ 2^a) :
    ∃ S : Finset V, S.card ≤ 2^((a+1)^17) ∧ ∀ x, Uses a A x → x ∈ S := by
  have hu : (insert 0 A).card ≤ 2^(a+1) := by
    rw [pow_succ,mul_two]
    exact (card_insert_le _ _).trans (Nat.add_le_add hA Nat.one_le_two_pow)
  obtain ⟨S,hS,h⟩ := Uses.alphabet_aux (ha.trans (Nat.le_succ _)) hu
  exact ⟨S,hS,fun x hx => h x (hx.mono (Nat.le_succ _))⟩

variable {M : (Fin d → ℚ) →ₗ[ℚ] V}

lemma Columns.mono (h : Columns a A M) (hab : a ≤ b) : Columns b A M :=
  fun i => (h i).mono hab

lemma map_columns (M : (Fin d → ℚ) →ₗ[ℚ] V) (w : Fin d → ℚ) :
    M w = ∑ i, w i • M (Pi.single i 1) := by
  have hw : w = (∑ i, w i • (Pi.single i 1 : Fin d → ℚ)) := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg M hw).trans (by rw [map_sum]; simp only [map_smul])

lemma Columns.eval (h : Columns a A M) (ha : 2 ≤ a) (hd : d ≤ a) {w : Fin d → ℚ}
    (hw : Short.SmallVec (2^a) w) : Uses (a^5) A (M w) := by
  rw [map_columns M w]
  exact Uses.combo ha hd hw h

#print axioms Uses.combo
#print axioms Uses.alphabet
#print axioms Columns.eval
end Cyclic.Orders.Coefficients
end
