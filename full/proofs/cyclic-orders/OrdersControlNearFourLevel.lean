import OrdersControlNearFourRep
import OrdersApexNearFourGroup

/-! Evaluation of a suspended element at filtration n has ordinary
degree at most the coordinate weight minus n. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period
open Sharp.Balance (Word)

variable {d n : ℕ} {G : Model d}

lemma curve_term {x : Jet G} (hx : (H G).level n x) (i : Fin d)
    (j : Fin (G.w i)) (hj : G.w i - j.val < n) :
    terms G ((raw G).encode x) i j = 0 := by
  have he : (raw G).level n ((raw G).encode x) := (raw G).encode_level hx
  refine he (key G (some ⟨i,j⟩)) ?_
  change weight G _ < _
  rwa [weight_key,wt]

lemma time_level {x : Jet G} (hx : (H G).level n x) (z : ℝ) :
    G.level n (atTime G x z) := by
  intro i hi
  unfold atTime value curve
  apply Finset.sum_eq_zero
  intro j _
  rw [curve_term hx i j (by omega),zero_mul]

lemma time_deg {x : Jet G} (hx : (H G).level n x) (i : Fin d) :
    uni.deg (G.w i - n) (fun z => atTime G x z i) := by
  unfold atTime value curve
  refine uni.sum (f := fun (j : Fin (G.w i)) z =>
    terms G ((raw G).encode x) i j * bin j z) (fun j _ => ?_)
  by_cases h : G.w i - j.val < n
  · simp only [curve_term hx i j h,zero_mul]
    exact uni.const _
  exact uni.scale _ (uni.mono (by omega) (bin_deg uni uni_id _))

lemma word_deg {w : Fin d → ℕ} {k : ℕ} {f} (hf : Sharp.Balance.Word w k f)
    {x : ℝ → Vec d} (hx : ∀ i, uni.deg (w i-n) (fun z => x z i)) :
    uni.deg (k-n) (fun z => f (x z) (x z)) := by
  induction hf with
  | const c => exact uni.const _
  | left i _ ih | right i _ ih => exact uni.mono (by omega) (uni.mul (hx i) ih)
  | add _ _ ih ig => exact uni.add ih ig
  | mono h _ ih => exact uni.mono (Nat.sub_le_sub_right h _) ih

lemma clock_low {x : Jet G} (hx : (H G).level n x) (hn : 1 < n) : tick G x = 0 := by
  have he : (raw G).level n ((raw G).encode x) := (raw G).encode_level hx
  refine he (key G none) ?_
  change weight G _ < _
  rwa [weight_key,wt]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

abbrev Source := H (P.model m)
abbrev Target := (raised P).model m

def family (x : Jet (P.model m)) (z : ℝ) := P.matrix m (atTime (P.model m) x z)

theorem at_family {x} (hx : (Source P m).level n x) :
    At P n (tick (P.model m) x) (family P m x) where
  valid _ := P.valid_matrix m _
  clock := clock_low hx
  low q i j he hl z :=
    (P.matrix_level m n _).mp (time_level hx z) q i j he (by have := P.drop he; omega)
  degree q i j he := by
    simp only [family,P.matrix_key m _ q he]
    rw [← P.weight_key m q he]
    exact word_deg ((P.raw m).encode_word .fst (P.key m q i j he))
      (x := atTime (P.model m) x) (time_deg hx)

def image (x : Jet (P.model m)) :=
  lift P (tick (P.model m) x) (family P m x)

theorem image_valid (x) : (raised P).Valid m (image P m x) :=
  (at_family P m ((Source P m).level_one x)).valid_lift

theorem image_mul (x y) : image P m ((Source P m).mul x y) = image P m x * image P m y := by
  unfold image Source
  rw [tick_mul]
  apply (at_family P m ((Source P m).level_one x)).product
  intro z q
  rw [family,atTime_mul,P.matrix_mul,Pi.mul_apply]
  rfl

def hom : (Source P m).Hom (Target P m) where
  toFun x := (raised P).coords m (image P m x)
  mul x y := by
    rw [image_mul,(raised P).coords_mul m (image_valid P m x) (image_valid P m y)]
  lattice x hx := (raised P).coords_integral m
    (lift_integral (tick_int _ hx) (fun z => (P.matrix_integral m _).mp (atTime_int _ hx z)))
  level n x hx := by
    rw [(raised P).matrix_level,(raised P).matrix_coords m (image_valid P m x)]
    exact (at_family P m hx).level

@[simp] lemma hom_matrix (x) : (raised P).matrix m ((hom P m).toFun x) = image P m x :=
  (raised P).matrix_coords m (image_valid P m x)

#print axioms at_family
#print axioms hom
end Clock
end Cyclic.Orders.NearFour
end
