import SharpControlFrameInverse

/-! Transport the ordered model and its cycles through an adapted frame. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

lemma descend_map {f : Vec d → Vec e} (hc : Continuous f)
    (he : ∀ {x y}, G.EquivMod x y → H.EquivMod (f x) (f y)) :
    ∃ q : G.Space → H.Space, Continuous q ∧ ∀ x, q (G.project x) = H.project (f x) := by
  let q : G.Space → H.Space :=
    Quotient.lift (fun x : G.Point => H.project (f x))
      (fun _ _ h => H.project_eq.mpr (he (QuotientGroup.leftRel_apply.mp h)))
  exact ⟨q,(QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
    (H.project_continuous.comp hc),fun _ => rfl⟩

namespace Frame
variable (F : Frame G)

def op (x y : Vec d) := F.decode (G.mul (F.encode x) (F.encode y))

@[simp] theorem encode_op (x y : Vec d) :
    F.encode (F.op x y) = G.mul (F.encode x) (F.encode y) := F.encode_decode _
@[simp] theorem op_zero (x : Vec d) : F.op x 0 = x := by simp [op]
@[simp] theorem zero_op (x : Vec d) : F.op 0 x = x := by simp [op]

theorem op_assoc (x y z : Vec d) : F.op (F.op x y) z = F.op x (F.op y z) :=
  F.encode_injective (by simp [G.assoc])

lemma law (i : Fin d) : Cross G.w (G.w i) (fun x y => F.op x y i - (x i + y i)) := by
  have h : WMap G.w G F.op :=
    F.decode_word ((F.encode_word .fst).prod (F.encode_word .snd))
  simpa only [F.op_zero,F.zero_op,Pi.zero_apply,add_zero] using (h i).mixed

def model : Model d where
  w := G.w
  positive := G.positive
  degree := G.degree
  sorted := G.sorted
  mul := F.op
  assoc := F.op_assoc
  ordered x y h := by rw [op,F.encode_ordered x y h,F.decode_encode]
  law := F.law
  mul_integral hx hy := F.decode_integral (G.mul_integral (F.encode_integral hx)
    (F.encode_integral hy))

theorem cost_model : cost F.model = cost G := rfl

lemma equiv {x y : Vec d} :
    F.model.EquivMod x y ↔ G.EquivMod (F.encode x) (F.encode y) := by
  rw [Model.equiv_iff,Model.equiv_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,F.encode_integral ha,(F.encode_op x a).symm⟩
  rintro ⟨a,ha,he⟩
  refine ⟨_,F.decode_integral ha,F.encode_injective ?_⟩
  rw [show F.model.mul = F.op from rfl,F.encode_op,F.encode_decode,he]

def changeCycle (g : Cycle G p) : Cycle F.model p where
  path n := F.decode (g.path n)
  curve i := (F.decode_word .fst i).grading curveGrading (x := g.path) (y := g.path) g.curve g.curve
  zero := by simp [g.zero]
  periodic x y he := F.equiv.mpr (by simpa only [F.encode_decode] using! g.periodic x y he)

theorem on_space : ∃ q : F.model.Space → G.Space, Continuous q ∧
    ∀ x, q (F.model.project x) = G.project (F.encode x) :=
  descend_map F.encode_continuous (fun h => F.equiv.mp h)

#print axioms model
#print axioms changeCycle
#print axioms on_space
end Frame
end Cyclic.Sharp.Balance
