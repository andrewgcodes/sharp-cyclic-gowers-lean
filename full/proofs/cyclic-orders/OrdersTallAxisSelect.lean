import OrdersTallSlope
import OrdersRectExactFourStep

/-! Select one test family valid on many rows.
The retained row density uses the label budget. Counting
surviving formal tests uses the product of the budgets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Axis
open NearFour
variable [Scale]


variable {I : Type} {p r s r' s' : ℕ}

structure AxisInput (A t : ℕ) [NeZero p] (D : Domain p) (Z : ZMod p → Vec r)
    (Y : ZMod p → Vec s) (Q : I → BiAffine r s) (f : ZMod p → ZMod p → I → ℝ) : Prop where
  density : eps (A*t^labelExp) ≤ pr D
  left : Lifts (A*t^labelExp) Z
  right : Lifts (A*t^labelExp) Y
  linear : Freiman (L D) Z
  ranks : ∀ a, Rank (A*t^labelExp) (fun x => D (a,x)) (f a)
  bound : ∀ a x, D (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^wordExp)
  congr : ∀ a x, D (a,x) → ∀ i, Whole (f a x i - value Z Y Q a x i)

structure AxisOutput (C t : ℕ) [NeZero p] (D : Domain p) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (P : Finset I) (D' : Domain p) (Z' : ZMod p → Vec r')
    (Y' : ZMod p → Vec s') (P' : Finset I) (i₀ : I) (B U : I → BiAffine r' s') : Prop where
  subset : ∀ a, D' a → D a
  density : eps (C*t^labelExp) ≤ pr D'
  left : Lifts (C*t^labelExp) Z'
  right : Lifts (C*t^labelExp) Y'
  l_ext : Refines Z Z'
  r_ext : Refines Y Y'
  linear : Freiman (R D') Y'
  subtests : P' ⊆ P
  pivot : i₀ ∈ P'
  count : P.card ≤ 2^(C*t^entropyExp) * P'.card
  equation : ∀ a x i, value Z' Y' B a x i =
    (value Z Y Q a x i - value Z Y Q a x i₀) - value Z' Y' U a x i
  bound : ∀ a, L D' a → ∀ x i, |value Z' Y' U a x i| ≤ (2:ℝ)^(C*t^wordExp)
  vertical : Vertical (C*t^wordExp) D' Y' (value Z' Y' B) P'
  same : ∀ a a', L D' a → L D' a' →
    (∀ x, R D x → ∀ i ∈ P, Whole (value Z Y Q a x i - value Z Y Q a' x i)) →
    ∀ x i, value Z' Y' U a x i = value Z' Y' U a' x i

def AxisStep : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {I : Type} [Fintype I] {r s : ℕ}
    (D : Domain p) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (f : ZMod p → ZMod p → I → ℝ) (P : Finset I),
    P.Nonempty → AxisInput A t D Z Y Q f →
    ∃ (r' s' : ℕ) (D' : Domain p) (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s')
      (P' : Finset I) (i₀ : I) (B U : I → BiAffine r' s'), AxisOutput C t D Z Y Q P D' Z' Y' P' i₀ B U

variable {n m t A C : ℕ} [Fintype I]
  {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Q : I → BiAffine r s} {f : ZMod p → ZMod p → I → ℝ}

structure AxisSelection [NeZero p] (A C t : ℕ) (D : Domain p) (Z : ZMod p → Vec r)
    (Q : I → BiAffine r s) (P : Finset I) (χ : Fin s → ZMod p)
    (S : ZMod p → Prop) (T : Finset I) (B : Set (Slope χ)) : Prop where
  rows : ∀ a, S a → fullRows (2*A*t^labelExp) D a
  mass : eps (C*t^labelExp) ≤ pr S
  sub : T ⊆ P
  count : P.card ≤ 2^(C*t^entropyExp)*T.card
  symm : SymmZero B
  mem : ∀ a, S a → deltas (fun i => slopeMk χ (coeff (Q i) (Z a))) T ⊆ B
  bound : HalvingCover (sums (2^(t^wordExp)) B) (sums (2^(C*t^wordExp)) (slopeCell χ 2)) (C*t^entropyExp)

theorem axis_select (hc : RowCover) (hh : Halving) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p r s : ℕ} [Fact (Nat.Prime p)] {I : Type} [Fintype I]
    {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    {Q : I → BiAffine r s} {f : ZMod p → ZMod p → I → ℝ}
    (P : Finset I), P.Nonempty → AxisInput A t D Z Y Q f →
    ∀ χ : Fin s → ZMod p, (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
      ∃ S T B, AxisSelection A C t D Z Q P χ S T B := by
  obtain ⟨c,_,hcover⟩ := hc (2*A) (by omega)
  obtain ⟨k,_,hhalf⟩ := hh (3*A+c) (by omega)
  let C := 2*A+k
  refine ⟨C,by unfold C; omega,?_⟩
  intro t ht p r s inst I fin D Z Y Q f P hP h χ hχ
  let E := fullRows (2*A*t^labelExp) D
  have ha : 1 ≤ A*t^labelExp := Nat.mul_pos hA (by positivity)
  have he : eps (2*A*t^labelExp) ≤ pr E := by
    unfold E fullRows
    rw [mul_assoc]
    exact Ordered.prune_both (P := D) ha h.density
  have hmass : (domain E Z).Nonempty := by
    obtain ⟨a,h⟩ := Cube.pr_exists ((eps_pos _).trans_le he)
    exact ⟨_,domain_mem _ h⟩
  let : DecidableEq (Label p r) := fun x y => Classical.propDecidable (x = y)
  have hg : (domain E Z - domain E Z).card ≤ 2^((3*A+c)*t^labelExp)*(domain E Z).card := by
    refine (graph_small h.left he).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hy := h.right.mono (Nat.mul_le_mul_right (t^labelExp) (by omega : A ≤ 2*A))
  have hall (y : Label p r) (hy' : y ∈ domain E Z) :
      HalvingCover (sums (2^(t^wordExp)) (deltas (act Q χ y) P)) (slopeCell χ 2) ((3*A+c)*t^entropyExp) := by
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

#print axioms axis_select

end Cyclic.Orders.Joint.Tall
end
