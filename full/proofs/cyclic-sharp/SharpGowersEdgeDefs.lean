import SharpGowersYoung
import SharpGowersTwist
import SharpNetworkPairDefs

/-! Joint four-cube data and the opposite faces seen from a chosen axis. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

abbrev Corner4 := Finset (Fin 4)
abbrev Forms4 (d : ℕ) := Corner4 → Vec d → Vec d → ℝ
abbrev Phases4 (d : ℕ) := Corner4 → Z d → ℂ

def affine4 {V : Type} [Add V] (q : Corner4 → V) : Prop :=
  ∀ w i j, i ≠ j → q w + q (insert i (insert j w)) = q (insert i w) + q (insert j w)

def unitAffine4 {d : ℕ} (θ : Phases4 d) : Prop :=
  ∀ w i j n, i ≠ j → θ w n * θ (insert i (insert j w)) n =
    θ (insert i w) n * θ (insert j w) n

structure Joint {d : ℕ} (M : Corner4 → IMat d) (B : Forms4 d)
    (θ : Phases4 d) (F : Family4 d) : Prop where
  conditions : ∀ w, Conditions (M w) (B w) (θ w) (F w)
  matrix : affine4 M
  form : affine4 B
  phase : unitAffine4 θ

variable {d : ℕ} {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d} {F : Family4 d}

def cellFun (f : Vec d → ℂ) (x : Torus d) := f (Ext.rep x)
def volumeMass (f : Vec d → ℂ) := moment16 (cellFun f)
def majorant (F : Family4 d) := ∏ w, (volumeMass (F w))^((5:ℝ)/16)

theorem volumeMass_nn (f : Vec d → ℂ) : 0 ≤ volumeMass f := moment16_nn _

theorem majorant_nn (F : Family4 d) : 0 ≤ majorant F :=
  prod_nonneg fun _ _ => Real.rpow_nonneg (volumeMass_nn _) _

def low (i : Fin 4) (w : Corner) := w.map i.succAboveEmb
def high (i : Fin 4) (w : Corner) := insert i (low i w)

theorem not_low (i : Fin 4) (w : Corner) : i ∉ low i w := by
  intro he
  obtain ⟨j,_,hj⟩ := mem_map.mp he
  exact i.succAbove_ne j hj

theorem low_insert (i : Fin 4) (w : Corner) (j : Fin 3) :
    low i (insert j w) = insert (i.succAbove j) (low i w) := by simp [low]

theorem high_insert (i : Fin 4) (w : Corner) (j : Fin 3) :
    high i (insert j w) = insert (i.succAbove j) (high i w) := by
  rw [high,low_insert,insert_comm,high]

theorem affine4.edge {V : Type} [AddCommGroup V] {q : Corner4 → V} (hq : affine4 q)
    (i : Fin 4) (w : Corner) :
    q (low i w) - q (high i w) = q ∅ - q {i} := by
  induction w using Finset.induction_on with
  | empty => simp [high,low]
  | @insert j w _ ih =>
    rw [← ih,low_insert, high]
    rw [low_insert,high]
    have he := hq (low i w) i (i.succAbove j) (i.succAbove_ne j).symm
    rw [sub_eq_sub_iff_add_eq_add,he,add_comm]

theorem Joint.pair (h : Joint M B θ F) (i : Fin 4) :
    PairCondition (M ∅ - M {i}) (B ∅ - B {i}) (lowerFace F i) (upperFace F i) := by
  refine ⟨M ∘ low i,M ∘ high i,B ∘ low i,B ∘ high i,θ ∘ low i,θ ∘ high i,
    fun w => h.conditions _, fun w => h.conditions _, h.matrix.edge i,h.form.edge i,?_⟩
  intro t w j k n hjk
  let u := i.succAbove j
  let v := i.succAbove k
  have huv : u ≠ v := Fin.succAbove_right_injective.ne hjk
  have ha := h.phase (low i w) u v n huv
  have hb := h.phase (high i w) u v n huv
  have hc := congrFun (congrFun (h.form (high i w) u v huv) t) (castZ n)
  simp only [Pi.add_apply] at hc
  simp only [pairPhase,Function.comp_apply,low_insert,high_insert]
  have he : ∀ a b c d e f : ℂ, (a*conj (b*c))*(d*conj (e*f)) =
      (a*d) * conj ((b*e)*(c*f)) := by intros; simp only [map_mul]; ring
  rw [he,he,ha,hb,← phase_add,← phase_add,hc]

theorem split_product {α : Type} [CommMonoid α] (i : Fin 4) (v : Corner4 → α) :
    (∏ w, v w) = (∏ w : Corner, v (low i w)) * ∏ w : Corner, v (high i w) := by
  have he : (univ : Finset (Fin 4)).powerset = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i)]
  have hm : (univ.erase i).powerset = univ.map (mapEmbedding i.succAboveEmb).toEmbedding := by
    symm
    apply eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨w,_,rfl⟩ := mem_map.mp hs
      exact mem_powerset.mpr fun j hj => mem_erase.mpr
        ⟨fun e => not_low i w (e ▸ hj), mem_univ _⟩
    · simp
  rw [← powerset_univ,he,prod_powerset_insert (notMem_erase i _),hm,prod_map,prod_map]
  rfl

theorem majorant_pair (F : Family4 d) (i : Fin 4) :
    majorant F = ∏ w : Corner, ((volumeMass (lowerFace F i w))^((5:ℝ)/16) *
      (volumeMass (upperFace F i w))^((5:ℝ)/16)) := by
  rw [majorant,split_product i,prod_mul_distrib]
  rfl

#print axioms Joint.pair
end Cyclic.Sharp.Twist
