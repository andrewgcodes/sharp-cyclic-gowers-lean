import OrdersScaledGlobalRows
import OrdersRectNearFourIntegral

/-! The horizontal value of the word is zero in
the prime cycle. Therefore every lifted input coordinate is
an integer even when the target group has periods. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Sharp
open Cube (pr pr_mono)
open NearFour.Metric (Close balls)
open NearFour.Slope (Quad alt4)
open NearFour (Vec)
open Coefficients (chain lines)
open Ordered (Idx Row)
open Response (Point)
open Response.Return.Anchored.Plan.Packet (point)
open Response.TripleSlope (turn companion on_line)
open Response.Refine (Chosen shadow)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p d n m v k l r b a : ℕ} [Fact (Nat.Prime p)]
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G}
open Walks (Palette)
open NearFour (Lifts)
variable {A C : ℕ} {Z : Type} [AddCommGroup Z] [Module ℝ Z]
variable {φ : ZMod p → G} {cover : Z →+ G} {Y : ZMod p → Vec r} {q : ℕ}
open Denom.Exact (IBox)
open NearFour (Formal)
variable {w : Formal (ZMod p)}

section
lemma integral (hY : Lifts n Y) (hw : w.length ≤ 2^l) (he : w.eval id = 0)
    (L : Vec r →ₗ[ℝ] Z) (cover : Z →+ G) :
    IBox (l+n+1) (fun i => cover (L (Pi.single i 1))) (w.eval (fun x => cover (L (Y x)))) := by
  choose z hz h using NearFour.horizontal_integer hY hw he
  refine ⟨z,hz,?_⟩
  have hs : w.eval Y = ∑ i, z i • (Pi.single i 1 : Vec r) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,h i]
  have hL : w.eval (fun x => L (Y x)) = L (w.eval Y) := Formal.eval_map w L.toAddMonoidHom Y
  rw [Formal.eval_map,hL,hs,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,map_zsmul]

lemma word_error (hφ : ∀ x, Close π (2^m) (φ x)) (hw : w.length ≤ 2^l) :
    Close π (2^(l+(m+1))) (w.eval φ) := by
  have h (z : ZMod p × ZMod p) : Close π (2^(m+1)) (φ z.1 - φ z.2) := by
    rw [pow_succ,mul_two,sub_eq_add_neg]
    exact (hφ _).add (hφ _).neg
  unfold Close at h
  choose v hv he using h
  refine ⟨∑ z, w z • v z,?_,by simp only [Formal.eval,map_sum,map_zsmul,he]⟩
  apply (norm_sum_le _ _).trans
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (w.length:ℝ) ≤ 2^l from by exact_mod_cast hw)
    (by positivity))
  rw [Formal.length,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro z _
  apply (norm_zsmul_le _ _).trans
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (hv _) (by positivity)

#print axioms integral
#print axioms word_error
end

/-! No metric error is ever multiplied by a column
of the real linear map. Only the integral word length is used to
control its accumulated cost. -/
section
def NearBox (π : E →+ G) (R : ℝ) (P : Fin r → G) (n : ℕ) (x : G) :=
  ∃ y, IBox n P y ∧ Close π R (x-y)

def Global.generators (h : Global π cover φ n m) : Fin h.r → G :=
  fun i => cover (h.L (Pi.single i 1))

theorem Global.word (h : Global π cover φ n m) (hw : w.length ≤ 2^l)
    (ht : w.Valid h.u) (he : w.eval id = 0) :
    NearBox π (2^(l+(m+1))) h.generators (l+n+1) (h.q • w.eval φ) := by
  refine ⟨_,integral h.lift hw he h.L cover,?_⟩
  let f := fun x => cover (h.L (h.Y x))
  let t := h.T ∘ h.u
  have h₀ (x) : Close π (2^m) ((h.q • φ - f - t) x) := h.ok x
  have ht' : w.eval t = 0 := ht.eval_eq_zero _ (fun _ _ e => congrArg h.T e)
  have hh := word_error h₀ hw
  have hs : w.eval (h.q • φ) = h.q • w.eval φ :=
    Formal.eval_map w (AddMonoidHom.mk' (fun x : G => h.q • x) (fun a b => smul_add _ a b)) φ
  rw [Formal.eval_sub_fun,ht',sub_zero,Formal.eval_sub_fun,hs] at hh
  exact hh

#print axioms Global.word
end

end Cyclic.Orders.Joint.ScaledPair
end
