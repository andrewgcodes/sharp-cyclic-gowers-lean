import OrdersApexNearFourTorsionDetect
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Exponent

/-! A short tuple of ambient characters leaves a kernel of small
exponent inside J. For a single element, the index of the characters
vanishing there is at least the order of that element by duality. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Torsion
variable {G : Type} [AddCommGroup G]

def null (χ : AddChar G ℂ) : AddSubgroup G where
  carrier := {x | χ x = 1}
  zero_mem' := χ.map_zero_eq_one
  add_mem' := by
    intro x y hx hy
    change χ x = 1 at hx
    change χ y = 1 at hy
    exact (χ.map_add_eq_mul _ _).trans (by rw [hx,hy,one_mul])
  neg_mem' := by
    intro x hx
    change χ x = 1 at hx
    exact (χ.map_neg_eq_inv x).trans (by rw [hx,inv_one])

def vanishing (x : G) : AddSubgroup (AddChar G ℂ) := null (AddChar.doubleDualEmb x)

variable [Fintype G]

theorem count (x : G) :
    addOrderOf x * Fintype.card (vanishing x) ≤ Fintype.card (AddChar G ℂ) := by
  let Q := AddChar G ℂ ⧸ vanishing x
  let _ := Fintype.ofFinite Q
  have ha : Fintype.card Q • x = 0 := by
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    have h : (Fintype.card Q • χ) ∈ vanishing x := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' (vanishing x) (Fintype.card Q • χ) = 0
      rw [map_nsmul]
      exact card_nsmul_eq_zero
    rw [AddChar.map_nsmul_eq_pow]
    exact h
  have ht := Nat.le_of_dvd (Fintype.card_pos (α := Q))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)
  refine (Nat.mul_le_mul_right _ ht).trans_eq ?_
  have eq := (vanishing x).card_eq_card_quotient_mul_card_addSubgroup.symm
  simpa only [Nat.card_eq_fintype_card,Q] using eq

def blind (d : ℕ) (x : G) : Finset (Fin d → AddChar G ℂ) :=
  univ.image (fun u : Fin d → vanishing x => fun i => (u i).val)

lemma blind_mem {d : ℕ} {x : G} {χ : Fin d → AddChar G ℂ} (h : ∀ i, χ i x = 1) :
    χ ∈ blind d x :=
  mem_image.mpr ⟨fun i => ⟨χ i,h i⟩,mem_univ _,rfl⟩

lemma blind_count {d M : ℕ} {x : G} (h : M ≤ addOrderOf x) :
    M^d * (blind d x).card ≤ Fintype.card (Fin d → AddChar G ℂ) := by
  refine (Nat.mul_le_mul_left _ (card_image_le (s := univ) (f :=
    fun u : Fin d → vanishing x => fun i => (u i).val))).trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ h).trans (count x)) _

theorem avoid {d M : ℕ} (J : AddSubgroup G) (h : Nat.card J < M^d) :
    ∃ χ : Fin d → AddChar G ℂ, ∀ x ∈ J, (∀ i, χ i x = 1) → addOrderOf x ≤ M := by
  let B (x : J) := if M < addOrderOf x.val then blind d x.val else ∅
  let T := univ.biUnion B
  let F := Fin d → AddChar G ℂ
  have hB (x : J) : M^d * (B x).card ≤ Fintype.card F := by
    unfold B
    split
    · exact blind_count (by omega)
    simp
  have ht : M^d * T.card < M^d * Fintype.card F := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_biUnion_le (s := univ) (t := B))) ?_
    rw [Finset.mul_sum]
    refine lt_of_le_of_lt (sum_le_sum (fun x _ => hB x)) ?_
    rw [sum_const,card_univ,smul_eq_mul]
    rw [Nat.card_eq_fintype_card] at h
    exact Nat.mul_lt_mul_of_pos_right h Fintype.card_pos
  obtain ⟨χ,_,hχ⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset F).card by rw [card_univ];exact Nat.lt_of_mul_lt_mul_left ht)
  refine ⟨χ,?_⟩
  intro x hx he
  by_contra! hh
  apply hχ
  refine mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,?_⟩
  simp only [B,hh,if_true]
  exact blind_mem he

def remaining {d : ℕ} (J : AddSubgroup G) (χ : Fin d → AddChar G ℂ) : AddSubgroup G :=
  J ⊓ ⨅ i, null (χ i)

omit [Fintype G] in
lemma mem_remaining {d : ℕ} (J : AddSubgroup G) (χ : Fin d → AddChar G ℂ) (x : G) :
    x ∈ remaining J χ ↔ x ∈ J ∧ ∀ i, χ i x = 1 := by
  rw [remaining,AddSubgroup.mem_inf,AddSubgroup.mem_iInf]
  rfl

theorem cut {d M : ℕ} (J : AddSubgroup G) (h : Nat.card J < M^d) :
    ∃ (D : ℕ) (χ : Fin d → AddChar G ℂ), 1 ≤ D ∧ D ≤ M ∧
      ∀ x ∈ J, (∀ i, χ i x = 1) → D • x = 0 := by
  obtain ⟨χ,hχ⟩ := avoid J h
  let U := remaining J χ
  obtain ⟨g,hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (G := U) AddMonoid.ExponentExists.of_finite
  refine ⟨AddMonoid.exponent U,χ,Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite,?_,?_⟩
  · obtain ⟨hj,he⟩ := (mem_remaining J χ _).mp g.property
    rw [← hg,← AddSubgroup.addOrderOf_coe g]
    exact hχ g hj he
  intro x hx hc
  let y : U := ⟨x,(mem_remaining J χ x).mpr ⟨hx,hc⟩⟩
  exact congrArg (fun v : U => v.val) (AddMonoid.exponent_nsmul_eq_zero y)

end Torsion

theorem torsion_cut (A : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (J : AddSubgroup G),
    Nat.card J ≤ 2^(A*n^2) → ∃ (d D : ℕ) (χ : Fin d → AddChar G ℂ),
      d ≤ C*n ∧ 1 ≤ D ∧ D ≤ 2^(C*n) ∧ ∀ x ∈ J, (∀ i, χ i x = 1) → D • x = 0 := by
  refine ⟨A+1,Nat.succ_pos _,?_⟩
  intro n hn G _ _ J hJ
  have h : Nat.card J < (2^n)^(A*n+1) := by
    rw [← pow_mul]
    exact hJ.trans_lt (pow_lt_pow_right₀ (by decide) (by nlinarith))
  obtain ⟨D,χ,hD,hd,hχ⟩ := Torsion.cut J h
  refine ⟨_,D,χ,by rw [add_mul,one_mul];omega,hD,hd.trans ?_,hχ⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

#print axioms finite_detect
#print axioms Torsion.count
#print axioms Torsion.cut
#print axioms torsion_cut
end Cyclic.Orders.NearFour
end
