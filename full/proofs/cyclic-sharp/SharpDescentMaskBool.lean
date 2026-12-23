import SharpDescentMaskDefs
import SharpDescentPoly

/-! The annihilator of all degree-k upper-face parameters on a four-cube.
The sign is the usual Gowers conjugation sign. Descending through the
Boolean lattice shows that the remaining labels are determined by the
top vertices. For degree two these are exactly the five data of an
affine function, and for degree three just one constant. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open Finset Coord
open scoped Classical
set_option autoImplicit false

variable {d k : ℕ} {q q' : Vtx → Z d}

def signed (q : Vtx → Z d) (w : Vtx) := if w.card % 2 = 0 then q w else -q w
def testLabel (q : Vtx → Z d) (s : Vtx) :=
  ∑ w : Vtx, if s ⊆ w then signed q w else 0
def Survives (k : ℕ) (q : Vtx → Z d) : Prop :=
  ∀ s : Vtx, s.card ≤ k → testLabel q s = 0

lemma high_unique (h : Survives k q) (h' : Survives k q')
    (he : ∀ s : Vtx, k < s.card → q s = q' s) : q = q' := by
  funext s
  apply strongDownwardInductionOn (n := 4) (p := fun t => q t = q' t) s _
    (by simpa using card_le_univ s)
  intro t ih _
  rcases lt_or_ge k t.card with ht|ht
  · exact he t ht
  have hsum : testLabel q t = testLabel q' t := (h t ht).trans (h' t ht).symm
  have hrest :
      (∑ w ∈ univ.erase t, if t ⊆ w then signed q w else 0) =
      ∑ w ∈ univ.erase t, if t ⊆ w then signed q' w else 0 := by
    apply sum_congr rfl
    intro w hw
    by_cases hw' : t ⊆ w
    · have ew := ih (t₂ := w) (by simpa using card_le_univ w)
        (Finset.ssubset_iff_subset_ne.mpr ⟨hw', (mem_erase.mp hw).1.symm⟩)
      simp only [signed,ew]
    · simp [hw']
  unfold testLabel at hsum
  rw [← add_sum_erase _ _ (mem_univ t),← add_sum_erase univ
    (fun w => if t ⊆ w then signed q' w else 0) (mem_univ t),hrest] at hsum
  have hz := add_right_cancel hsum
  by_cases hp : t.card % 2 = 0 <;> simpa [signed,hp] using hz

lemma survives_poly {l : ℕ} (hl : k+l < 4)
    (h : ∀ i, BoolPoly l (fun w => (q w i : ℝ))) : Survives k q := by
  intro s hs
  have hp : BoolPoly k (mono s) := by
    simpa only [one_mul] using BoolPoly.term s hs 1
  funext i
  have he := (hp.mul (h i)).alternating hl
  apply Int.cast_injective (α := ℝ)
  rw [Pi.zero_apply,Int.cast_zero,← he,testLabel,Finset.sum_apply,Int.cast_sum]
  apply sum_congr rfl
  intro w _
  rcases Nat.mod_two_eq_zero_or_one w.card with hw|hw
  · have e : (-1:ℝ)^w.card = 1 := (Nat.even_iff.mpr hw).neg_one_pow
    by_cases hu : s ⊆ w <;> simp [pow_add,e,mono,hu,signed,hw,show (-1:ℝ)^4 = 1 by norm_num]
  · have e : (-1:ℝ)^w.card = -1 := (Nat.odd_iff.mpr hw).neg_one_pow
    by_cases hu : s ⊆ w <;> simp [pow_add,e,mono,hu,signed,hw,show (-1:ℝ)^4 = 1 by norm_num]

lemma constant_survives (z : Z d) : Survives 3 (fun _ => z) :=
  survives_poly (l := 0) (by decide) (fun _ => BoolPoly.const _)

lemma affine_survives (h : Gowers.Affine q) : Survives 2 q := by
  apply survives_poly (l := 1) (by decide)
  intro i
  have hi : Gowers.Affine (fun w => (q w i:ℝ)) := by
    intro w j hj
    have he := congrFun (h w j hj) i
    simp only [Pi.add_apply] at he
    dsimp only
    exact_mod_cast he
  exact hi.recover ▸ Lower.real_vertex _ _

theorem survives_three : Survives 3 q ↔ ∀ w, q w = q univ := by
  constructor
  · intro h
    have he : q = fun _ => q univ := by
      apply high_unique h (constant_survives _)
      intro s hs
      have e : s = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,Fintype.card_fin]; omega)
      rw [e]
    exact fun w => congrFun he w
  · intro h
    exact (funext h : q = fun _ => q univ).symm ▸ constant_survives _

def interpolate (q : Vtx → Z d) (w : Vtx) : Z d :=
  q univ + ∑ i ∈ wᶜ, (q (univ.erase i) - q univ)

lemma interpolate_affine (q : Vtx → Z d) : Gowers.Affine (interpolate q) := by
  let g := fun i => q (univ.erase i) - q univ
  have he (w : Vtx) : interpolate q w = q univ + ((∑ i, g i) - ∑ i ∈ w, g i) := by
    exact congrArg (q univ + ·) (eq_sub_of_add_eq (sum_compl_add_sum w g))
  intro w i hi
  simp only [he,sum_insert hi,sum_empty,sum_singleton]
  abel

lemma interpolate_high (q : Vtx → Z d) (w : Vtx) (hw : 2 < w.card) :
    q w = interpolate q w := by
  have hc := card_compl w
  rw [Fintype.card_fin] at hc
  rcases (show wᶜ.card = 0 ∨ wᶜ.card = 1 by omega) with hz|hz
  · rw [interpolate,card_eq_zero.mp hz,sum_empty,add_zero,(Finset.compl_eq_empty_iff w).mp (card_eq_zero.mp hz)]
  · obtain ⟨i,hi⟩ := card_eq_one.mp hz
    have he : w = univ.erase i := by rw [← compl_singleton,← hi,compl_compl]
    rw [interpolate,hi,sum_singleton,add_sub_cancel,he]

theorem survives_two : Survives 2 q ↔ Gowers.Affine q :=
  ⟨fun h => by
    have he := high_unique h (affine_survives (interpolate_affine q)) (interpolate_high q)
    exact he.symm ▸ interpolate_affine q,
    affine_survives⟩

#print axioms high_unique
#print axioms survives_three
#print axioms survives_two

end Cyclic.Sharp.Vertical
