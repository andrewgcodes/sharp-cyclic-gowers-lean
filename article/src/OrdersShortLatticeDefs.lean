import OrdersQuotDefs
import SharpControlWords

/-! Ordered coordinates for a specified lattice in a logarithmic law.
The forward chart runs from the ordered coordinates to logarithmic
coordinates. Both directions preserve the weighted polynomial grading. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}

structure Straightening (G : LogGroup d) (L : Set (Vec d)) where
  model : Model d
  step : model.step = G.step
  weights : model.w = G.w
  encode : Vec d → Vec d
  decode : Vec d → Vec d
  encode_decode : ∀ x, encode (decode x) = x
  decode_encode : ∀ x, decode (encode x) = x
  encode_zero : encode 0 = 0
  decode_zero : decode 0 = 0
  encode_mul : ∀ x y, encode (model.mul x y) = G.mul (encode x) (encode y)
  decode_mul : ∀ x y, decode (G.mul x y) = model.mul (decode x) (decode y)
  encode_level : ∀ n x, G.level n (encode x) ↔ model.level n x
  decode_level : ∀ n x, model.level n (decode x) ↔ G.level n x
  encode_integral : ∀ x, encode x ∈ L ↔ integral x
  decode_integral : ∀ x, integral (decode x) ↔ x ∈ L
  encode_continuous : Continuous encode
  decode_continuous : Continuous decode
  encode_smooth : ContDiff ℝ ∞ encode
  decode_smooth : ContDiff ℝ ∞ decode
  encode_word : ∀ i, Cyclic.Sharp.Balance.Word G.w (G.w i) (fun x _ => encode x i)
  decode_word : ∀ i, Cyclic.Sharp.Balance.Word G.w (G.w i) (fun x _ => decode x i)
  triangular : ∀ i : Fin d, ∃ a : ℚ, 0 < a ∧ ∀ x y : Vec d,
    (∀ j, j < i → x j = y j) → encode x i - encode y i = (x i - y i) * a

namespace Straightening
variable (S : Straightening G L)

def equiv : Vec d ≃ₜ Vec d where
  toFun := S.encode
  invFun := S.decode
  left_inv := S.decode_encode
  right_inv := S.encode_decode
  continuous_toFun := S.encode_continuous
  continuous_invFun := S.decode_continuous

lemma decode_neg (x : Vec d) : S.decode (-x) = S.model.inv (S.decode x) := by
  symm
  apply S.model.inv_unique
  have he := G.line x 1 (-1)
  rw [one_smul,neg_one_smul,add_neg_cancel,zero_smul] at he
  rw [← S.decode_mul,he,S.decode_zero]

lemma encode_inv (x : Vec d) : S.encode (S.model.inv x) = -S.encode x := by
  have h := S.decode_neg (S.encode x)
  rw [S.decode_encode] at h
  rw [← h,S.encode_decode]

lemma decode_equiv_iff (x y : Vec d) :
    S.model.EquivMod (S.decode x) (S.decode y) ↔ G.mul (-x) y ∈ L := by
  rw [Model.EquivMod,← S.decode_neg,← S.decode_mul,S.decode_integral]

end Straightening
end Cyclic.Orders.Nil
end
