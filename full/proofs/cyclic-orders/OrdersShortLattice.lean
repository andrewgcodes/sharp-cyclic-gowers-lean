import OrdersShortLatticeWord

/-! Ordered coordinates for an arbitrary lattice in a logarithmic
group. Integral closure is used only for the transported operation in
ordered coordinates. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}

namespace LatticeChart.Frame
variable (F : Frame G L)

def op (x y : Vec d) := F.decode (G.mul (F.encode x) (F.encode y))

@[simp] lemma encode_op (x y : Vec d) :
    F.encode (F.op x y) = G.mul (F.encode x) (F.encode y) := F.encode_decode _

@[simp] lemma zero_op (x : Vec d) : F.op 0 x = x := by
  rw [op,F.encode_zero,id_left,F.decode_encode]

@[simp] lemma op_zero (x : Vec d) : F.op x 0 = x := by
  rw [op,F.encode_zero,id_right,F.decode_encode]

lemma op_assoc (x y z : Vec d) : F.op (F.op x y) z = F.op x (F.op y z) :=
  F.reflect_eq (by simp only [F.encode_op,G.assoc])

lemma op_word : WMap G F.op :=
  F.decode_word ((F.encode_word .fst).prod (F.encode_word .snd))

lemma op_law (i : Fin d) : Cross G.w (G.w i) (fun x y => F.op x y i - (x i + y i)) := by
  simpa only [op_zero,zero_op,Pi.zero_apply,add_zero] using (F.op_word i).mixed

def model : Model d where
  step := G.step
  w := G.w
  positive := G.positive
  degree := G.degree
  sorted := G.sorted
  mul := F.op
  assoc := F.op_assoc
  ordered x y h := by rw [op,F.ordered x y h,F.decode_encode]
  law := F.op_law
  mul_integral hx hy := (F.decode_integral _).mpr
    (F.lat.mul (F.encode_mem hx) (F.encode_mem hy))

def chart : Straightening G L where
  model := F.model
  step := rfl
  weights := rfl
  encode := F.encode
  decode := F.decode
  encode_decode := F.encode_decode
  decode_encode := F.decode_encode
  encode_zero := F.encode_zero
  decode_zero := F.decode_zero
  encode_mul := F.encode_op
  decode_mul x y := by
    apply F.reflect_eq
    change F.encode (F.decode (G.mul x y)) = F.encode (F.op (F.decode x) (F.decode y))
    rw [F.encode_op,F.encode_decode,F.encode_decode,F.encode_decode]
  encode_level := F.encode_level
  decode_level := F.decode_level
  encode_integral := F.encode_integral
  decode_integral := F.decode_integral
  encode_continuous := F.encode_smooth.continuous
  decode_continuous := F.decode_smooth.continuous
  encode_smooth := F.encode_smooth
  decode_smooth := F.decode_smooth
  encode_word := F.encode_word .fst
  decode_word := F.decode_word .fst
  triangular := F.triangular

end LatticeChart.Frame

def Lat.straighten (h : Lat G L) : Straightening G L := (LatticeChart.frame h).chart

lemma Lat.exists_straightening (h : Lat G L) : Nonempty (Straightening G L) :=
  ⟨h.straighten⟩

#print axioms Lat.straighten
#print axioms Lat.exists_straightening
end Cyclic.Orders.Nil
end
