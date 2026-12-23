import OrdersMomentsExactFourFibre
import OrdersMomentsExactFourSaturationBudget

/-! Saturating a local kernel at polynomial resolution, including
the vector-valued version with a joint image bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate
variable {p A n d : ℕ} [Fact (Nat.Prime p)] {U : Fin d → ZMod p}

def tuple (S : Finset (ZMod p)) := fun i : Fin S.card => (S.equivFin.symm i).val

omit [Fact (Nat.Prime p)] in
lemma tuple_range (S : Finset (ZMod p)) : Set.range (tuple S) = (S : Set (ZMod p)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.equivFin.symm i).property
  · intro h
    exact ⟨S.equivFin ⟨x,h⟩,by simp [tuple]⟩

lemma polar_size (hd : d ≤ A*n^2) (hn : 2 ≤ n) {S : Finset (ZMod p)}
    (hs : S.Nonempty) (hc : p ≤ 2^fibreBits A n d * S.card) :
    (2^modBits A n)^d * (polar S).card ≤ (2^n)^(rowFactor A*n^2) := by
  have h : (polar S).card ≤ 4 * 2^fibreBits A n d := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
    rw [mul_assoc]
    exact (polar_card hs).trans (Nat.mul_le_mul_left _ hc)
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← pow_mul,show (4:ℕ) = 2^2 from rfl,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (row_bits hn hd)

lemma act {V : Type} [AddCommGroup V] [Module (ZMod p) V] {M : ZMod p → V}
    (hA : 1 ≤ A) (hn : 2 ≤ n) (hp : threshold A n ≤ p) (hd : d ≤ A*n^2)
    (hu : 1 ∈ Set.range U) (hM : Respects U M)
    (hj : (univ.filter (Bohr U (eps (A*n))) |>.image M).card ≤ 2^(A*n^3)) :
    ∃ T : Finset (ZMod p), T.card ≤ factor A*n^2 ∧ Set.range U ⊆ T ∧
      ∀ x, (∀ y ∈ T, |center (y*x)| ≤ eps (factor A*n)) → M x = 0 := by
  have hl : 3 ≤ baseBits A n := by unfold baseBits; nlinarith
  have hm : eps (baseBits A n) ≤ eps (A*n) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega : A ≤ A+1)))
  have hi : (univ.filter (Bohr U (eps (baseBits A n))) |>.image M).card ≤ 2^(A*n^3) :=
    le_trans (card_le_card (image_mono M (fun _ hx => mem_filter.mpr
      ⟨mem_univ _,(Bohr.mono (mem_filter.mp hx).2 hm)⟩))) hj
  obtain ⟨S,hS,hc,hz⟩ := kernel_cell hl hM hi
  have hlarge := Nat.lt_of_mul_lt_mul_left
    ((threshold_mono hd).trans_le (hp.trans hc))
  have hx : ∃ x ∈ S, x ≠ 0 := by
    by_contra! h
    have h' : S ⊆ {0} := fun x hx => mem_singleton.mpr (h x hx)
    have h₁ : 1 ≤ (2*d+5)^d := Nat.one_le_pow _ _ (by omega)
    exact (not_lt_of_ge ((card_le_card h').trans (by simpa using h₁))) hlarge
  have hb : 1 < (2:ℕ)^n := Nat.one_lt_two_pow (by omega)
  let P := marker (U := U) hx hb.le (by unfold eps; positivity : 0 ≤ eps (factor A*n)) (digit_radius hA hn hd)
  obtain ⟨T,hT,ht⟩ := annihilator hb Nat.one_le_two_pow (mod_size hA hn hd)
    (polar_size hd hn hS hc) P
  refine ⟨T ∪ univ.image U,?_,?_,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add hT
      (card_image_le.trans (by simp : (univ : Finset (Fin d)).card ≤ d))).trans (total_rank hd))
  · rintro _ ⟨i,rfl⟩
    exact mem_union_right _ (mem_image_of_mem U (mem_univ i))
  intro x h
  have hN : Narrow U (eps (factor A*n)) T x :=
    ⟨fun i => h _ (mem_union_right _ (mem_image_of_mem U (mem_univ i))),
      fun y hy => h y (mem_union_left _ hy)⟩
  exact kernel hu hM hz hlarge
    (recover (v := rows U S) fun a ha => ht ha x hN)

end Saturate

open Saturate in
theorem saturation : Saturation := by
  intro A hA
  refine ⟨factor A,by unfold factor;omega,fun n hn => ⟨threshold A n,?_⟩⟩
  intro p _ hp d hd V _ _ U M hu hm hj
  obtain ⟨T,hT,hU,h⟩ := act hA hn hp hd hu hm hj
  refine ⟨T.card,hT,tuple T,by rwa [tuple_range],?_⟩
  intro x hx
  apply h x
  intro y hy
  obtain ⟨i,rfl⟩ := (show y ∈ Set.range (tuple T) by rwa [tuple_range])
  exact hx i

#print axioms saturation
end Cyclic.Orders.NearFour.Exact
end
