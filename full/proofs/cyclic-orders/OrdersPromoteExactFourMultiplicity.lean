import OrdersPromoteExactFourCore

/-! Lifting a bounded input scale to a larger fixed scale. Enumerate
multiplicities of the finitely many original centres. This handles
arbitrarily large test sets even at bounded t. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {A V : Set G} {t s J C : ℕ}

lemma counts_cover (h : HalvingCover A V J) (n : ℕ) :
    HalvingCover (sums (2^n) A) (sums (2^n) V) ((n+1)*2^J) := by
  obtain ⟨U,hu,hU⟩ := h
  let f := fun z : U → Fin (2^n+1) => ∑ u : U, (z u).val • u.val
  refine ⟨univ.image f,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
    have he : 2^n+1 ≤ 2^(n+1) := by
      rw [pow_succ];have := Nat.one_le_two_pow (n := n);omega
    exact (Nat.pow_le_pow_left he U.card).trans (Nat.pow_le_pow_right (by positivity) hu)
  intro x hx
  obtain ⟨g,hg,rfl⟩ := (sums_iff _).mp hx
  choose a ha he using fun i => hU _ (hg i)
  let b := fun i => (⟨a i,ha i⟩ : U)
  let r := fun u : U => univ.filter (fun i => b i = u)
  let z : U → Fin (2^n+1) := fun u =>
    ⟨(r u).card,Nat.lt_succ_of_le (by simpa using card_le_univ (r u))⟩
  have hz : f z = ∑ i, a i := by
    simpa only [sum_const] using! (sum_fiberwise' univ b (fun u : U => u.val))
  refine ⟨_,mem_image_of_mem f (mem_univ z),?_⟩
  rw [hz,← sum_sub_distrib]
  simpa only [card_univ,Fintype.card_fin] using
    sums_mem univ (fun i => g i - a i) (A := V) (fun i _ => he i)

lemma counts_cost (hs : 2 ≤ s) (hJ : 2^J ≤ s) (hc : 1 ≤ C) :
    (s^9+1)*2^J ≤ C*s^17 := by
  have hp : 1 ≤ s^9 := Nat.pow_pos (by omega)
  calc
    _ ≤ (s^9+s^9)*s := Nat.mul_le_mul (Nat.add_le_add_left hp _) hJ
    _ = 2*s^10 := by ring
    _ ≤ s*s^10 := Nat.mul_le_mul_right _ hs
    _ = s^11 := by ring
    _ ≤ s^17 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hc

lemma lift_input (ha : SymmZero A) (hv : SymmZero V) (hc : 1 ≤ C)
    (h : HalvingCover (sums (2^(t^9)) A) V (C*t^17)) (hs : 2 ≤ s)
    (hlarge : t = s ∨ 2^(C*t^17) ≤ s) :
    HalvingCover (sums (2^(s^9)) A) (sums (2^(s^9)) V) (C*s^17) := by
  rcases hlarge with rfl|hJ
  · exact h.mono Set.Subset.rfl (sums_single hv.1 Nat.one_le_two_pow) le_rfl
  exact (counts_cover (h.mono (sums_single ha.1 Nat.one_le_two_pow)
    Set.Subset.rfl le_rfl) (s^9)).mono Set.Subset.rfl Set.Subset.rfl (counts_cost hs hJ hc)

#print axioms counts_cover
#print axioms lift_input
end Cyclic.Orders.NearFour.Exact.Halve
end
