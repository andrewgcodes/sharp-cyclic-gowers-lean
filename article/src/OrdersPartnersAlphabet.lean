import OrdersPartnersAlphabetInduction

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Coefficients Denom.Exact
open Cube (values defect)

/-- The common columns and the tag map may both be selected from
the original image, including when the cost radius is zero. -/
theorem bounded_alphabet_mem (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m t : ℕ}, 2 ≤ n → n ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
    ∀ (B : Balls V), Short.Lift.Stable B →
    ∀ (D : Finset V), D.card ≤ 2^n →
    ∀ (f : (Fin r → H) → V), (values f).card ≤ 2^m →
    (∀ i : Fin r, ∀ x : Fin r → H, ∀ a b : H,
      ∃ z ∈ D, B.near t (defect (fun u => f (Function.update x i u)) a b - z)) →
    ∃ (P : Fin (m^C) → V) (T : (Fin r → H) → V),
      (∀ i, P i ∈ values f) ∧ (values T).card ≤ 2^(C*n) ∧ (∀ x, T x ∈ values f) ∧
      ∀ x, Thick B (m^C*t) (RBox (m^C) P) (f x - T x) := by
  obtain ⟨c,hc,h⟩ := Alphabet.all r hr
  refine ⟨c+2,by omega,?_⟩
  intro n m t hn hm H V _ _ _ _ B hB D hd f hf hδ
  obtain ⟨P,hp,ht⟩ := h hn hm B hB D hd _ hf f (Cube.value_mem f) hδ
  obtain ⟨T,hT,hsize,hfit⟩ := Alphabet.tags_recenter ht
  have hb : (m^c+1)*2 ≤ m^(c+2) := by
    have hpos : 0 < m^c := pow_pos (by omega) _
    rw [pow_add]
    have hbig := Nat.mul_le_mul_left (m^c) (Nat.pow_le_pow_left (hn.trans hm) 2)
    omega
  let e : Fin (m^c) ↪ Fin (m^(c+2)) := Fin.castLEEmb (by omega)
  let U := Function.extend e P (fun _ => f 0)
  have he (i) : U (e i) = P i := e.injective.extend_apply _ _ _
  refine ⟨U,T,?_,hsize.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right n (by omega))),hT,?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [he]
      exact hp _
    · rw [show U i = _ from Function.extend_apply' _ _ _ hi]
      exact Cube.value_mem _ _
  intro x
  exact Thick.mono (hfit x) (Nat.mul_le_mul_right _ hb)
    (fun _ hv => Short.box_embed e he (hv.mono hb))

theorem bounded_alphabet (r : ℕ) (hr : 1 ≤ r) : BoundedAlphabet r := by
  obtain ⟨C,hC,h⟩ := bounded_alphabet_mem r hr
  refine ⟨C,hC,?_⟩
  intro n m t hn hm H V _ _ _ _ B hB D hd f hf hδ
  obtain ⟨P,T,hp,hsize,hT,hfit⟩ := h hn hm B hB D hd f hf hδ
  have hpos : 1 ≤ m^C := Nat.one_le_pow _ _ (by omega)
  exact ⟨P,T,fun i => Uses.of_mem hpos (mem_union_left _ (hp i)),hsize,
    fun x => Uses.of_mem hpos (mem_union_left _ (hT x)),hfit⟩

#print axioms bounded_alphabet_mem
#print axioms bounded_alphabet

end Cyclic.Orders.Agreement
end
