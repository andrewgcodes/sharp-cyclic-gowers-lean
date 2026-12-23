import OrdersControlBasisChangeInverse

/-! Transport the ordered model and its cycles through an adapted frame. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Balance (Word)
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

namespace BasisChange
variable (F : BasisChange G)

def op (x y : Vec d) := F.decode (G.mul (F.encode x) (F.encode y))

@[simp] theorem encode_op (x y : Vec d) :
    F.encode (F.op x y) = G.mul (F.encode x) (F.encode y) := F.encode_decode _
@[simp] theorem op_zero (x : Vec d) : F.op x 0 = x := by simp [op]
@[simp] theorem zero_op (x : Vec d) : F.op 0 x = x := by simp [op]

theorem op_assoc (x y z : Vec d) : F.op (F.op x y) z = F.op x (F.op y z) :=
  F.encode_injective (by simp [G.assoc])

lemma law (i : Fin d) : Cross G.w (G.w i) (fun x y => F.op x y i - (x i + y i)) := by
  have h : G.WMap G.w F.op :=
    F.decode_word ((F.encode_word .fst).prod (F.encode_word .snd))
  simpa only [F.op_zero,F.zero_op,Pi.zero_apply,add_zero] using (h i).mixed

def model : Model d where
  step := G.step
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

#print axioms model
#print axioms changeCycle
end BasisChange
end Cyclic.Orders.Nil.Balance
