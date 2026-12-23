import OrdersCoefficientsPrepare
import OrdersOrderedMetricDifference

/-! From a common list plus tags to short coordinate data before
projection. The same tag-difference operator acts on both tables. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric.Lifting
open Ordered Coefficients Denom.Exact Short
open scoped Classical
set_option autoImplicit false

variable {m r n L t d e a : ℕ} {H V : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] {P : Fin d → V} {B : Balls V}
  {A : Finset V} {F : Tab m r H V}

def count (m r a n : ℕ) := diffCost m r * (a*n)
def size (m r a L : ℕ) := (L^a + 1)*count m r a L

lemma count_pos (m r : ℕ) (ha : 1 ≤ a) : n ≤ count m r a n :=
  (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ (by unfold diffCost; positivity))

lemma count_le (m r a : ℕ) (h : n ≤ L) : count m r a n ≤ size m r a L :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

lemma power_le (m r : ℕ) (ha : 1 ≤ a) (hl : 2 ≤ L) : L^a ≤ size m r a L :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by
    exact (by omega : 1 ≤ L).trans (count_pos m r ha)))

omit [Module ℚ V] in
lemma enlarged (ha : 1 ≤ a) (h : n ≤ L)
    {x : V} (hx : (combined B (L^a*t) L P).near (count m r a n) x) :
    Thick B (size m r a L*t) (RBox (size m r a L) P) x := by
  have hc : count m r a n ≤ count m r a L :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  have hs : L ≤ L^a := Nat.le_self_pow (by omega) _
  refine (from_combined hx).mono ?_ (fun _ h => h.mono (Nat.mul_le_mul (by omega) hc))
  rw [← mul_assoc,Nat.mul_comm (count m r a n)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) hc)

omit [Fintype H] [AddCommGroup H] in
lemma coordinates {W : Fin e → V} (h : Err m r n (Thick B t (RBox L W)) F) :
    ∃ (g : Tab m r H V) (X : Tab m r H (Fin e → ℚ)), E m r n g ∧
      (∀ p x z, SmallVec (2^L) (X p x z)) ∧
      ∀ p x z, B.near t (F p x z - g p x z - Fintype.linearCombination ℚ W (X p x z)) := by
  obtain ⟨g,hg,hh⟩ := h
  unfold Thick at hh
  choose y hy he using hh
  have hs (p x z) : ∃ w, SmallVec (2^L) w ∧ Fintype.linearCombination ℚ W w = y p x z :=
    Network.RankBound.realize (hy p x z)
  choose X hX hx using hs
  exact ⟨g,X,hg,hX,fun p x z => by rw [hx]; exact he p x z⟩

lemma input (ha : 1 ≤ a) (h : TableAt m r a) (hB : Lift.Stable B)
    (hn : 2 ≤ n) (hl : n ≤ L) (hd : d ≤ L)
    (hA : A.card ≤ 2^L) (hf : ∀ p x z, F p x z ∈ A) (hp : ∀ i, P i ∈ A)
    (hF : Table m r n L (Thick B t (RBox L P)) F) :
    ∃ (e : ℕ) (U : (Fin e → ℚ) →ₗ[ℚ] V) (G : Tab m r H V) (X : Tab m r H (Fin e → ℚ)),
      e ≤ size m r a L ∧ Columns (size m r a L) A U ∧
      Table m r (count m r a n) (size m r a L)
        (Thick B (size m r a L*t) (RBox (size m r a L) P)) G ∧
      E m r (count m r a n) (F-G) ∧
      (∀ p x z, SmallVec (2^(size m r a L)) (X p x z)) ∧
      ∀ p x z, Thick B (size m r a L*t) (RBox (size m r a L) P) (G p x z - U (X p x z)) := by
  obtain ⟨e,W,he,hW,hr⟩ := h hn hl hd B hB A F P hA hf hp hF
  obtain ⟨g,X,hg,hX,hx⟩ := coordinates hr
  let U := Fintype.linearCombination ℚ W
  let C := combined B (L^a*t) L P
  have ha' : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
  have h1 : 1 ≤ a*n := (by omega : 1 ≤ n).trans ha'
  have hs : L ≤ L^a := Nat.le_self_pow (by omega) _
  have hreg : Table m r (a*n) (L^a) (C.near (a*n)) F := by
    refine hF.mono ha' hs (fun _ h => C.mono h1 (to_combined ?_))
    exact h.mono (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ L^a)) (fun _ h => h)
  have hh (p x z) : C.near (a*n) (F p x z - g p x z - U (X p x z)) := by
    apply C.mono h1
    refine ⟨0,(words L P).zero 1,?_⟩
    rw [sub_zero,one_mul]
    exact hx p x z
  obtain ⟨G,Y,hG,hY,hg',hy⟩ := hreg.difference hg hX U hh
  have hle := power_le m r ha (hn.trans hl)
  have hw : diffCost m r*(L^a+1) ≤ size m r a L := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha (by omega : 0 < L)))
  refine ⟨e,U,G,Y,he.trans hle,?_,hG.mono le_rfl hw (fun _ h => enlarged ha hl h),
    hg',fun p x z => (hY p x z).bits_mono hw,fun p x z => enlarged ha hl (hy p x z)⟩
  intro i
  have hUi : U (Pi.single i 1) = W i := by
    simp [U,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  rw [hUi]
  exact (hW i).mono hle

#print axioms input
end Cyclic.Orders.Rect.Metric.Lifting
end
