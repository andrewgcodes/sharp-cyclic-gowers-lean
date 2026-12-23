import SharpPartnersRareAffine
import SharpDenomBalanceTest

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false

variable {d e p : ℕ} {G : Model d} {H : Model e}

namespace Rarity

lemma eval_one {k : Z (count G 1)} (hk : k ≠ 0) (g : Cycle G p) :
    (Test.one G k hk).value g.path = pairing k (part G 1 (lead 1 g.path)) :=
  pairing_liftZ G 1 k _

lemma eval_two {l : Z (count G 2)} (hl : l ≠ 0)
    (hC : ∀ a b, pairing l (C G a b) = 0) (g : Cycle G p) :
    (Test.two G l hl hC).value g.path = pairing l (part G 2 (lead 2 g.path)) :=
  pairing_liftZ G 2 l _

lemma eval_three {μ : Z (count G 3)} (hm : μ ≠ 0)
    (hD : ∀ a x, pairing μ (D G a x) = 0) (g : Cycle G p) :
    (Test.three G μ hm hD).value g.path = pairing μ (part G 3 (lead 3 g.path)) :=
  pairing_liftZ G 3 μ _

lemma zero_label (x : Vec d) : pairing 0 x = 0 := by simp [pairing]

lemma second {l : Z (count G 2)} {μ : Z (count G 3)} (hne : l ≠ 0 ∨ μ ≠ 0)
    (hC : ∀ a b, pairing l (C G a b) = 0) (hD : ∀ a x, pairing μ (D G a x) = 0) :
    Rare G (fun g h => secondValue G l μ g h) := by
  by_cases hm : μ = 0
  · have hl := hne.resolve_right (not_not.mpr hm)
    apply constant (Test.two G l hl hC)
    intro p g h
    rw [eval_two,secondValue,hm,zero_label,mul_zero,add_zero]
  · apply affine (Test.three G μ hm hD)
    intro p g
    exact ⟨pairing l (part G 2 (lead 2 g.path)),fun h => by rw [eval_three]; rfl⟩

lemma first_affine {k : Z (count G 1)} {l : Z (count G 2)} (hne : k ≠ 0 ∨ l ≠ 0)
    (hC : ∀ a b, pairing l (C G a b) = 0) :
    Rare G (fun g h => firstValue G k l g h) := by
  by_cases hl : l = 0
  · have hk := hne.resolve_right (not_not.mpr hl)
    apply constant (Test.one G k hk)
    intro p g h
    simp only [eval_one,firstValue,hl,zero_label,add_zero]
  · apply affine (Test.two G l hl hC)
    intro p g
    refine ⟨pairing k (part G 1 (lead 1 g.path)),fun h => ?_⟩
    simp only [eval_two,firstValue,map_sub,map_smul,smul_eq_mul,hC,sub_zero]

/-- Pairing with the middle-layer label gives the obstruction form
for the horizontal escape estimate. -/
def obstructionForm (G : Model d) (l : Z (count G 2)) :
    LinearMap.BilinForm ℝ (Horiz G) :=
  (LinearMap.llcomp ℝ (Horiz G) (Middle G) ℝ (pairing l)).comp (Clinear G)

lemma obstruction_eval (l : Z (count G 2)) (a b : Horiz G) :
    obstructionForm G l a b = pairing l (C G a b) := by
  rw [← Clinear_apply]
  rfl

lemma obstruction_integral (l : Z (count G 2)) (x y : Horiz G)
    (hx : integral x) (hy : integral y) :
    ∃ m : ℤ, obstructionForm G l x y = m := by
  rw [obstruction_eval]
  exact pairing_whole l (C_integral G hx hy)

lemma obstruction_nonsymmetric {l : Z (count G 2)}
    (hC : ¬∀ a b, pairing l (C G a b) = 0) :
    ∃ x y, obstructionForm G l x y ≠ obstructionForm G l y x := by
  by_contra! h
  apply hC
  apply (kills_C_iff G l).mpr
  intro a b
  rw [B,map_sub,← obstruction_eval,← obstruction_eval,h,sub_self]

lemma first_expansion (k : Z (count G 1)) (l : Z (count G 2)) (g : Cycle G p) (h : ℕ) :
    let a := part G 1 (lead 1 g.path)
    firstValue G k l g h = pairing k a + (h:ℝ)*pairing l (part G 2 (lead 2 g.path))
      - obstructionForm G l (fun i => Int.fract ((h:ℝ)*a i)) a
      - obstructionForm G l a (fun i => (⌊(h:ℝ)*a i⌋:ℝ)) := by
  have hr (x : Horiz G) : Ext.rep (Ext.torus x) = fun i => Int.fract (x i) :=
    funext fun i => Ext.rep_torus x i
  have ht (x : Horiz G) : realZ (Ext.floorTuple x) = fun i => (⌊x i⌋:ℝ) := rfl
  simp only [firstValue,map_sub,map_smul,smul_eq_mul,Int.cast_natCast,hr,
    obstruction_eval,Pi.smul_apply,ht]
  ring

#print axioms second
#print axioms first_affine
#print axioms first_expansion
end Rarity

end Cyclic.Sharp.Balance
end
