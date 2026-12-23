import OrdersNetworkPairHorizontal
import OrdersGowersHaarBool

/-! A cube of pairs is exactly a cube one dimension higher whose
opposite faces have equal real horizontal coordinates. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)
open Model

def glue {Y : Type} (f g : Vertex k → Y) (w : Vertex (k+1)) : Y :=
  if 0 ∈ w then g (eraseAt 0 w) else f (eraseAt 0 w)

@[simp] lemma glue_lower {Y : Type} (f g : Vertex k → Y) (w : Vertex k) :
    glue f g (lower 0 w) = f w := by simp [glue]

@[simp] lemma glue_upper {Y : Type} (f g : Vertex k → Y) (w : Vertex k) :
    glue f g (upper 0 w) = g w := by simp [glue]

def flatten (x : Vertex k → Vec (dim G)) :=
  glue (fun v => (left G).toFun (x v)) (fun v => (right G).toFun (x v))

@[simp] lemma flat_lower (x : Vertex k → Vec (dim G)) (v : Vertex k) :
    flatten G x (lower 0 v) = (left G).toFun (x v) := glue_lower _ _ _

@[simp] lemma flat_upper (x : Vertex k → Vec (dim G)) (v : Vertex k) :
    flatten G x (upper 0 v) = (right G).toFun (x v) := glue_upper _ _ _

lemma cube_flat {x : Vertex k → Vec (dim G)} (h : (H G).Cube x) :
    G.Cube (flatten G x) := by
  apply (G.cube_faces_iff 0 _).mpr
  constructor
  · simpa only [Function.comp_def,flat_lower] using! (left G).cube h
  intro j
  simp only [flat_lower,flat_upper]
  by_cases hj : 2 ≤ G.w j
  · let t : Up G := ⟨j,hj⟩
    have hc := (raw G).encode_cube h (key G (.inr t))
    change BoolPoly (weight G (key G (.inr t))) _ at hc
    rw [weight_key,wt] at hc
    change BoolPoly _ (fun w => sndVec G ((raw G).encode (x w)) t.val -
      fstVec G ((raw G).encode (x w)) t.val)
    simp only [second_up,add_sub_cancel_left]
    exact hc
  simp only [← same G _ j (lt_of_not_ge hj),sub_self]
  exact Coord.BoolPoly.const _

def separate (c : Vertex (k+1) → Vec d) (v : Vertex k) :=
  pack G (c (lower 0 v)) (c (upper 0 v))

lemma separate_cube {c : Vertex (k+1) → Vec d} (hc : G.Cube c) :
    (H G).Cube (separate G c) := by
  apply (raw G).decode_cube (c := fun v => rawPack G (c (lower 0 v)) (c (upper 0 v)))
  intro j
  revert j
  apply keys
  · intro i
    change BoolPoly (weight G (key G (.inl i))) _
    simp only [weight_key,wt,pack_base]
    exact (G.cube_lower 0 hc).boolPoly i
  intro i
  change BoolPoly (weight G (key G (.inr i))) _
  simp only [weight_key,wt,pack_diff]
  exact ((G.cube_faces_iff 0 c).mp hc).2 i.val

lemma displacement_const {c : Vertex (k+1) → Vec d} (hc : G.Cube c)
    (v : Vertex k) : horizontal G (c (upper 0 v)) - horizontal G (c (lower 0 v)) =
    horizontal G (c (upper 0 ∅)) - horizontal G (c (lower 0 ∅)) := by
  have hzero {n : ℕ} {f : Vertex k → ℝ} (hf : BoolPoly n f) (hn : n = 0) :
      f v = f ∅ := by
    induction hf with
    | term s hs r =>
      have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he,mono]
    | add _ _ ih ig => exact congrArg₂ (· + ·) ih ig
  funext i
  exact hzero (((G.cube_faces_iff 0 c).mp hc).2 i.val) (by rw [i.property])

lemma flat_separate {c : Vertex (k+1) → Vec d} (hc : G.Cube c)
    (h : horizontal G (c (upper 0 ∅)) - horizontal G (c (lower 0 ∅)) = 0) :
    flatten G (separate G c) = c := by
  funext w
  obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
  · rw [flat_lower,separate,pack_left]
  rw [flat_upper,separate,pack_right G]
  exact (horizontal_agree G).mp (sub_eq_zero.mp ((displacement_const G hc v).trans h)).symm

#print axioms cube_flat
#print axioms separate_cube
#print axioms flat_separate
end Cyclic.Orders.Nil.Pair
end
