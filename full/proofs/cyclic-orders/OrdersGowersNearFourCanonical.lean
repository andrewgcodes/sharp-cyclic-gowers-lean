import OrdersGowersNearFourPredictDefs
import GowersExtraction
import ControlPeriodChar

/-! Canonical representatives have one binary carry in each coordinate.
Appending a block adds its dimension to the defect bit bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Priority
open Finset Sharp
open scoped Classical
set_option autoImplicit false
variable {n r d p : ℕ} [NeZero p]

def canonical (γ : Fin d → ZMod p) (x : ZMod p) : Vec d :=
  fun i => ((γ i*x).val:ℝ)/p

lemma canonical_range (γ : Fin d → ZMod p) (x : ZMod p) (i : Fin d) :
    0 ≤ canonical γ x i ∧ canonical γ x i < 1 := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_lt_one hp).mpr (Nat.cast_lt.mpr (ZMod.val_lt _))⟩

lemma carry (γ : Fin d → ZMod p) (x y : ZMod p) (i : Fin d) :
    canonical γ x i + canonical γ y i - canonical γ (x+y) i = 0 ∨
    canonical γ x i + canonical γ y i - canonical γ (x+y) i = 1 := by
  simp only [canonical,mul_add,← add_div]
  rcases lt_or_ge ((γ i*x).val + (γ i*y).val) p with h|h
  · left
    rw [ZMod.val_add_of_lt h,Nat.cast_add,sub_self]
  · right
    rw [← Nat.cast_add,ZMod.val_add_val_of_le h,Nat.cast_add,add_div,div_self
      (Nat.cast_ne_zero.mpr (NeZero.ne p))]
    ring

omit [NeZero p] in
lemma value_card {X Y W : Type} [Fintype X] (f : X → Y) (S : Finset W)
    (g : W → Y) (h : ∀ x, ∃ w ∈ S, g w = f x) : (Cube.values f).card ≤ S.card := by
  apply le_trans _ (card_image_le (f := g) (s := S))
  apply card_le_card
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr (h x)

theorem regular_canonical (γ : Fin d → ZMod p) : Regular d (canonical γ) := by
  let decode (b : Fin d → Bool) : Vec d := fun i => if b i then 1 else 0
  have bv (x y : ZMod p) (i : Fin d) :
      ∃ b : Bool, (if b then (1:ℝ) else 0) = defect (canonical γ) (x,y) i := by
    rcases carry γ x y i with h|h
    · exact ⟨false,h.symm⟩
    exact ⟨true,h.symm⟩
  refine (value_card (defect (canonical γ)) univ decode ?_).trans (by simp)
  rintro ⟨x,y⟩
  choose b hb using bv x y
  exact ⟨b,mem_univ _,funext hb⟩

theorem regular_digit {Y : ZMod p → Vec r} (hy : Regular n Y) (β : Fin r → ZMod p) :
    Regular (n+r) (fun x => Y x - canonical β x) := by
  refine (value_card _ ((Cube.values (defect Y)) ×ˢ (Cube.values (defect (canonical β))))
    (fun w => w.1-w.2) ?_).trans ?_
  · intro z
    refine ⟨(defect Y z,defect (canonical β) z),mem_product.mpr
      ⟨Cube.value_mem _ _,Cube.value_mem _ _⟩,?_⟩
    unfold defect
    funext i
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  rw [card_product,pow_add]
  exact Nat.mul_le_mul hy (regular_canonical β)

theorem regular_append {Y : ZMod p → Vec r} (hy : Regular n Y) (γ : Fin d → ZMod p) :
    Regular (n+d) (fun x => Fin.append (Y x) (canonical γ x)) := by
  refine (value_card _ ((Cube.values (defect Y)) ×ˢ (Cube.values (defect (canonical γ))))
    (fun w => Fin.append w.1 w.2) ?_).trans ?_
  · intro z
    refine ⟨(defect Y z,defect (canonical γ) z),mem_product.mpr
      ⟨Cube.value_mem _ _,Cube.value_mem _ _⟩,?_⟩
    funext i
    cases i using Fin.addCases <;> simp [defect]
  rw [card_product,pow_add]
  exact Nat.mul_le_mul hy (regular_canonical γ)

theorem enlarge {Y : ZMod p → Vec r} (hy : Lifts n Y) (γ : Fin d → ZMod p)
    {m : ℕ} (hm : n+d ≤ m) : Lifts m (fun x => Fin.append (Y x) (canonical γ x)) := by
  have hnm : n ≤ m := by omega
  refine ⟨(Nat.add_le_add_right hy.size d).trans hm,?_,?_,?_⟩
  · intro x i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hy.bound x i).trans (pow_le_pow_right₀ (by norm_num) hnm)
    | right i =>
      rw [Fin.append_right,abs_of_nonneg (canonical_range γ x i).1]
      exact (canonical_range γ x i).2.le.trans (one_le_pow₀ (by norm_num))
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hy.character i
    | right i => exact ⟨γ i,fun x => ⟨0,by simp [canonical]⟩⟩
  intro _
  exact Nat.le_trans (regular_append hy.regular γ) (Nat.pow_le_pow_right (by decide) hm)

#print axioms regular_digit
#print axioms enlarge
end Cyclic.Orders.NearFour.Priority
end
