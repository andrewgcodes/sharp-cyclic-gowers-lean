import OrdersPromoteExactFourCount

/-! One deterministic potential step. Separation by four copies of C
is used before halving the word length. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {A X Y Z C : Set G} {b h : ℕ}

lemma separate (hx : X.Finite) (hc : SymmZero C) :
    ∃ T : Finset G, (↑T : Set G) ⊆ X ∧ covers X C T ∧
      ∀ x ∈ T, ∀ y ∈ T, x-y ∈ C → x=y := by
  let U := hx.toFinset.powerset.filter
    fun T : Finset G => (T : Set G).Pairwise (fun x y => x-y ∉ C)
  obtain ⟨T,ht,hmax⟩ := exists_max_image U Finset.card ⟨∅,by simp [U]⟩
  obtain ⟨hu,hs⟩ := mem_filter.mp ht
  have he := mem_powerset.mp hu
  refine ⟨T,fun _ h => hx.mem_toFinset.mp (he h),?_,
    fun x h y h' hxy => by_contra fun hn => hs h h' hn hxy⟩
  intro x hx'
  by_contra! hn
  have hx0 : x ∉ T := fun h => hn _ h (by rw [sub_self];exact hc.1)
  have hi : insert x T ∈ U := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (hx.mem_toFinset.mpr hx') he),?_⟩
    rw [coe_insert]
    exact hs.insert (fun y hy _ => ⟨hn y hy,fun h => hn y hy (by simpa using hc.2 _ h)⟩)
  have hh := hmax _ hi
  rw [card_insert_of_notMem hx0] at hh
  omega

theorem packing (hx : X.Finite) (hy : Y.Finite) (hc : SymmZero C) (hz : SymmZero Z)
    (hzc : Z ⊆ C) (hyc : Y ⊆ C) :
    number X (sums 4 C) * number Y (sums 2 Z) ≤ number (X+Y) Z := by
  obtain ⟨T,hT,ht,hs⟩ := separate hx (hc.iter 4)
  obtain ⟨R,hR,h⟩ := optimal (hx.add hy) hz.1
  let F := fun x => R.filter fun z => ∃ y ∈ Y, x+y-z ∈ Z
  have h₁ (x) (hx' : x ∈ T) : number Y (sums 2 Z) ≤ (F x).card := by
    apply le_trans (number_le (R := (F x).image (fun z => z-x)) _) card_image_le
    intro y hy'
    obtain ⟨z,hz',he⟩ := h _ (Set.add_mem_add (hT hx') hy')
    refine ⟨z-x,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz',y,hy',he⟩,rfl⟩,?_⟩
    rw [show y-(z-x) = x+y-z by abel]
    exact sums_single hz.1 (by decide) he
  have h₂ : (T : Set G).PairwiseDisjoint F := by
    intro x hx' y hy' hn
    apply disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨a,ha,ha'⟩ := (mem_filter.mp h₁).2
    obtain ⟨b,hb,hb'⟩ := (mem_filter.mp h₂).2
    have hd := sums_join (hc.sub (hzc ha') (hzc hb')) (hc.sub (hyc hb) (hyc ha))
    apply hn (hs _ hx' _ hy' _)
    rwa [show x-y = (x+a-z - (y+b-z)) + (b-a) by abel]
  have h₃ : T.biUnion F ⊆ R := by
    intro z hz'
    obtain ⟨x,_,h'⟩ := mem_biUnion.mp hz'
    exact (mem_filter.mp h').1
  calc
    _ ≤ T.card * number Y (sums 2 Z) := Nat.mul_le_mul_right _ (number_le ht)
    _ = ∑ _x ∈ T, number Y (sums 2 Z) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ x ∈ T, (F x).card := sum_le_sum h₁
    _ = (T.biUnion F).card := (card_biUnion h₂).symm
    _ ≤ _ := (card_le_card h₃).trans hR

theorem potential (ha : SymmZero A) (hf : A.Finite) (hz : SymmZero Z)
    (hc : SymmZero C) (hzc : Z ⊆ C) (hle : b ≤ h) :
    cost (sums h A) (sums 4 C) + cost (sums b A ∩ C) (sums 2 Z) ≤ cost (sums (h+h) A) Z := by
  have hy := (sums_finite hf b).inter_of_left C
  have h := cost_product (sums_finite hf h) hy (sums_null ha.1 _)
    ⟨sums_null ha.1 _,hc.1⟩ (sums_null hc.1 _) (sums_null hz.1 _)
    (packing (sums_finite hf _) hy hc hz hzc Set.inter_subset_right)
  apply h.trans
  rw [sums_add]
  exact cost_mono ((sums_finite hf _).add (sums_finite hf _)) hz.1
    (Set.add_subset_add_left (Set.inter_subset_left.trans (sums_order ha.1 hle))) Set.Subset.rfl

#print axioms potential
end Cyclic.Orders.NearFour.Exact.Halve
end
