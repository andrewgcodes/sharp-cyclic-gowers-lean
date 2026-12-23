import OrdersRectExactFourLabels
import OrdersOrderedNearFour
import OrdersPromoteExactFourCore

/-! The two different losses in a common family of coefficient tests.
The labels lose bits on scale t^8, the auxiliary tests on scale t^17. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical Pointwise
set_option autoImplicit false
variable {p r s n m t A C : ℕ} {I : Type} [Fintype I]
  {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Q : I → BiAffine r s} {f : ZMod p → ZMod p → I → ℝ}

def fullRows [NeZero p] (n : ℕ) (D : Domain p) (a : ZMod p) :=
  eps n ≤ pr (fun x => D (a,x))

lemma full_left [NeZero p] {a : ZMod p} (h : fullRows n D a) : L D a :=
  Cube.pr_exists ((eps_pos n).trans_le h)

structure Selection [NeZero p] (A C t : ℕ) (D : Domain p) (Z : ZMod p → Vec r)
    (Q : I → BiAffine r s) (P : Finset I) (χ : Fin s → ZMod p)
    (S : ZMod p → Prop) (T : Finset I) (B : Set (Slope χ)) : Prop where
  rows : ∀ a, S a → fullRows (2*A*t^8) D a
  mass : eps (C*t^8) ≤ pr S
  sub : T ⊆ P
  count : P.card ≤ 2^(C*t^17)*T.card
  symm : SymmZero B
  mem : ∀ a, S a → deltas (fun i => slopeMk χ (coeff (Q i) (Z a))) T ⊆ B
  bound : HalvingCover (sums (2^(t^9)) B) (sums (2^(C*t^9)) (slopeCell χ 2)) (C*t^17)

lemma domain_of_mem [NeZero p] {S : ZMod p → Prop} {y : Label p r}
    (hy : y ∈ domain S Z) : ∃ a, S a ∧ label Z a = y := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨a,(mem_filter.mp ha).2,rfl⟩

theorem select (hc : RowCover) (hh : Halving) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p r s : ℕ} [Fact (Nat.Prime p)] {I : Type} [Fintype I]
    {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    {Q : I → BiAffine r s} {f : ZMod p → ZMod p → I → ℝ}
    (P : Finset I), P.Nonempty → Input A t D Z Y Q f →
    ∀ χ : Fin s → ZMod p, (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
      ∃ S T B, Selection A C t D Z Q P χ S T B := by
  obtain ⟨c,_,hcover⟩ := hc (2*A) (by omega)
  obtain ⟨k,_,hhalf⟩ := hh (3*A+c) (by omega)
  let C := 2*A+k
  refine ⟨C,by unfold C; omega,?_⟩
  intro t ht p r s inst I fin D Z Y Q f P hP h χ hχ
  let E := fullRows (2*A*t^8) D
  have ha : 1 ≤ A*t^8 := Nat.mul_pos hA (by positivity)
  have he : eps (2*A*t^8) ≤ pr E := by
    unfold E fullRows
    rw [mul_assoc]
    exact Ordered.prune_both (P := D) ha h.density
  have hmass : (domain E Z).Nonempty := by
    obtain ⟨a,h⟩ := Cube.pr_exists ((eps_pos _).trans_le he)
    exact ⟨_,domain_mem _ h⟩
  let : DecidableEq (Label p r) := fun x y => Classical.propDecidable (x = y)
  have hg : (domain E Z - domain E Z).card ≤ 2^((3*A+c)*t^8)*(domain E Z).card := by
    refine (graph_small h.left he).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hy := h.right.mono (Nat.mul_le_mul_right (t^8) (by omega : A ≤ 2*A))
  have hall (y : Label p r) (hy' : y ∈ domain E Z) :
      HalvingCover (sums (2^(t^9)) (deltas (act Q χ y) P)) (slopeCell χ 2) ((3*A+c)*t^17) := by
    obtain ⟨a,ha',rfl⟩ := domain_of_mem hy'
    rw [act_label]
    refine HalvingCover.mono (hcover _ ht Y χ hy hχ (fun x => D (a,x)) P (f a)
      (fun i => (Q i).const + (Q i).left (Z a)) (fun i => coeff (Q i) (Z a))
      ha' ?_ ?_ ?_) (Set.Subset.refl _) (Set.Subset.refl _)
        (Nat.mul_le_mul_right _ (by omega))
    · exact fun x hx i => (h.bound a x hx i).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    · obtain ⟨d,hd,M,c,hf⟩ := h.ranks a
      exact ⟨d,hd.trans (Nat.mul_le_mul_right _ (by omega)),M,c,hf⟩
    · intro x hx i
      rw [← formula]
      exact h.congr a x hx i
  obtain ⟨S,hS,T,hT,B,hB,hs,ht',hm,hb⟩ :=
    hhalf _ ht (domain E Z) P hmass hP hg (act Q χ) _ (slopeCell_symm χ) hall
  obtain ⟨hs',hp⟩ := retain he hS hs
  have hkc : k ≤ C := Nat.le_add_left _ _
  refine ⟨fun a => label Z a ∈ S,T,B,hs',?_,hT,?_,hB,?_,?_⟩
  · simpa only [C,add_mul] using hp
  · exact ht'.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hkc)))
  · intro a ha
    simpa only [act_label] using hm (label Z a) ha
  · exact hb.mono (Set.Subset.refl _)
      (sums_order (slopeCell_symm χ).1 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ hkc))) (Nat.mul_le_mul_right _ hkc)

#print axioms select
end Cyclic.Orders.NearFour.Exact.Axis
end
