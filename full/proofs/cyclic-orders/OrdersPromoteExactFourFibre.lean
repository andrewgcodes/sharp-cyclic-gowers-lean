import OrdersPromoteExactFourTrace
import OrdersNetworkExactFourTree

/-! Restrict by a cell of the exposed sum alone. All other labels
remain hidden; for each of their possible choices the first summand
lies in the appropriate pool. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset Balls
open scoped Classical Pointwise
set_option autoImplicit false
variable {G L I : Type} [AddCommGroup G] [AddCommGroup L] {J k b : ℕ}
  {P P' : Finset I} {V Z : Set G} {S : Finset L}

lemma shrink (hp : P.Nonempty) (hz : SymmZero Z) {f : I → G}
    (hc : HalvingCover (deltas f P) Z J) :
    ∃ P' ⊆ P, P'.Nonempty ∧ P.card ≤ 2^J * P'.card ∧
      deltas f P' ⊆ sums 2 Z := by
  obtain ⟨U,hu,h⟩ := hc
  obtain ⟨a,ha⟩ := hp
  have he (x : I) : ∃ u : G, x ∈ P → u ∈ U ∧ f x-f a-u ∈ Z := by
    by_cases hx : x ∈ P
    · obtain ⟨u,h₁,h₂⟩ := h _ ⟨x,hx,a,ha,rfl⟩
      exact ⟨u,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using he
  let Q := fun u => P.filter fun x => g x = u
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun u => (Q u).card) ⟨_,(hg a ha).1⟩
  have hsize : P.card ≤ 2^J*(Q v).card := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo g P U from fun x hx => (hg x hx).1)]
    refine (sum_le_sum hm).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hu
  have hq : (Q v).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,mul_zero] at hsize
    exact (card_pos.mpr ⟨a,ha⟩).not_ge hsize
  refine ⟨Q v,filter_subset _ _,hq,hsize,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨hx,hgx⟩ := mem_filter.mp hx
  obtain ⟨hy,hgy⟩ := mem_filter.mp hy
  have ht := hz.sub (hg x hx).2 (hg y hy).2
  rwa [hgx,hgy,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at ht

lemma signed_mem (h : SymmZero Z) {x : G} (hx : x ∈ Z) {s : ℤ} (hs : |s| = 1) :
    s • x ∈ Z := by
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hs with hs|hs
  · rwa [hs,one_smul]
  rw [hs,neg_smul,one_smul]
  exact h.2 _ hx

def fam (M : L →+ (I → G)) (S : Finset L) (P : Finset I) (i : S) :=
  deltas (M i) P

def visible (k : ℕ) (w : Tree (↥S) k) := walk (fun i : ↥S => i.val) k w

def others (M : L →+ (I → G)) (P : Finset I) (Z : Set G) (b k : ℕ) (w : Tree (↥S) k) :=
  pool (2^k) b Z (univ.erase (0 : Fin (2^k))) (fun i => fam M S P (leaf k w i))

lemma move_eval (M : L →+ (I → G)) (w : Tree (↥S) k) (x y : I) :
    M (visible k w) x - M (visible k w) y =
      ∑ i, sign k i • (M (leaf k w i).val x - M (leaf k w i).val y) := by
  rw [visible,walk_sum,map_sum,Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
  simp only [map_zsmul,Pi.smul_apply,smul_sub]

lemma visible_cover (M : L →+ (I → G)) (hp : P.Nonempty)
    (w : Tree (↥S) k)
    (hc : ∀ i, HalvingCover (fam M S P (leaf k w i)) Z J) :
    HalvingCover (deltas (M (visible k w)) P) (sums (2^k) Z) (2^k*J) := by
  have ht := cover_sum (Z := Z) (n := 1) (J := J) univ
    (fun i => fam M S P (leaf k w i)) (by simpa using hc)
  rw [card_univ,Fintype.card_fin,mul_one] at ht
  refine ht.mono ?_ Set.Subset.rfl le_rfl
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [move_eval]
  exact member_sum _ _ _ fun i _ =>
    signed_mem (deltas_symm _ hp) ⟨x,hx,y,hy,rfl⟩ (sign_abs k i)

lemma others_fixed (M : L →+ (I → G)) (P : Finset I) (Z : Set G)
    (b k : ℕ) (w : Tree (↥S) k) (a : S) :
    others M P Z b k (resample k w a) = others M P Z b k w := by
  unfold others pool
  congr 1
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [leaf_resample k w _ _ (mem_erase.mp hi).1]

lemma in_pool (M : L →+ (I → G)) (hp : P.Nonempty) (hsub : P' ⊆ P)
    (w : Tree (↥S) k)
    (h : deltas (M (visible k w)) P' ⊆ sums 2 (sums (2^k) Z)) :
    sums b (fam M S P' (first k w)) ⊆
      sums b (fam M S P (first k w)) ∩ others M P Z b k w := by
  let T := (univ.erase (0 : Fin (2^k)))
  let A := fun i => fam M S P (leaf k w i)
  apply Set.subset_inter
  · apply sums_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hsub hx,y,hsub hy,rfl⟩
  have he : others M P Z b k w = sums b (sums 2 (sums (2^k) Z) + ∑ i ∈ T, A i) := by
    rw [sums_pair,← sums_mul,← sums_mul,show b*2*2^k = 2*2^k*b by ring]
    unfold others pool
    congr 1
    suffices ∀ U : Finset (Fin (2^k)), ∑ i ∈ U, sums b (A i) = sums b (∑ i ∈ U, A i) from this T
    intro U
    induction U using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty]; exact (nsmul_zero b).symm
    | @insert i U hi ih => rw [sum_insert hi,sum_insert hi,sums_pair,ih]
  rw [he]
  apply sums_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  let D := fun i => sign k i • (M (leaf k w i).val x - M (leaf k w i).val y)
  have ht : (∑ i ∈ T, -D i) ∈ ∑ i ∈ T, A i := by
    apply member_sum
    intro i _
    have hd := deltas_symm (M (leaf k w i).val) hp
    exact hd.2 _ (signed_mem hd ⟨x,hsub hx,y,hsub hy,rfl⟩ (sign_abs k i))
  have hs := Set.add_mem_add (h ⟨x,hx,y,hy,rfl⟩) ht
  rw [move_eval,sum_neg_distrib] at hs
  change (∑ i, D i) + -(∑ i ∈ T, D i) ∈ _ at hs
  rw [← add_sum_erase _ D (mem_univ 0)] at hs
  change D 0 + (∑ i ∈ T, D i) + -(∑ i ∈ T, D i) ∈ _ at hs
  rwa [add_neg_cancel_right,show D 0 = M (first k w).val x - M (first k w).val y by simp [D]] at hs

#print axioms shrink
#print axioms visible_cover
#print axioms in_pool
end Cyclic.Orders.NearFour.Exact.Halve
end
