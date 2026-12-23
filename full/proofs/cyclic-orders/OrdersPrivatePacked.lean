import OrdersPrivateField

/-! The three lists for a directed plane are chosen together.
The rank bound uses only common budgets, allowing different
charts at different numerical labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)

namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n m h b k l t o B K L w : ℕ}
  [Fact (Nat.Prime p)] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

structure CoversWords (M : Plane p r s d n A q) (a : ZMod p) (b k l t : ℕ)
    (σ : Seed p m h) (U : Fin w → V) (L : ℕ) : Prop where
  serve : M.Serves b k t σ U L
  lines : Lines A q a b U L
  field : M.FieldWords b l U L

lemma CoversWords.extend {M : Plane p r s d n A q} {a : ZMod p}
    {σ : Seed p m h} {U : Fin w → V} {W : Fin K → V}
    (hc : CoversWords M a b k l t σ U L) (hw : Includes W U) :
    CoversWords M a b k l t σ W L := by
  constructor
  · intro J _ S z i j T C c j₀ x u v h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact hw (hc.serve C c j₀ x u v h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  · intro J _ x z h₁ h₂ h₃ v h₄
    exact hw (hc.lines x z h₁ h₂ h₃ v h₄)
  intro J I _ _ z u y y' x v i j h₁ h₂ h₃ h₄ h₅
  exact hw (hc.field z u y y' x v i j h₁ h₂ h₃ h₄ h₅)

lemma width_mono (hr : r ≤ n) (hs : s ≤ n) (hd : d ≤ L) :
    width B r s d h ≤ width B n n L h :=
  Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul (by omega) (by omega)) (Nat.add_le_add
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)))

set_option maxHeartbeats 600000 in
theorem packed (M : Plane p r s d n A q) (a : ZMod p) (σ : Seed p m h) (B K : ℕ)
    (hK : 2 ≤ K) (hB : b+k+l+o+t+3+2*n ≤ B*K) (hh : h ≤ 2^o) (hd : d ≤ L)
    (hr : width B n n L h + 1 ≤ (2^K)^3) :
    ∃ U : Fin (3*width B n n L h) → V, M.CoversWords a b k l t σ U (8*K) := by
  have h₀ := width_mono (B:=B) (h:=h) M.hz.size M.hy.size hd
  have h₁ : (B+6)*((r+1)*(s+1)+(d+d)) ≤ width B n n L h :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) h₀
  have h₂ : (B+6)*(s+1+(d+d)) ≤ width B n n L h :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.le_mul_of_pos_left (s+1) (Nat.succ_pos r)) le_rfl)) h₁
  obtain ⟨j,hj,P,hP⟩ := M.serve (b:=b) (k:=k) (t:=t) σ B K hK (by omega) hh (by omega)
  obtain ⟨e,he,Q,hQ⟩ := M.lines (b:=b) a B K hK (by omega) (by omega)
  obtain ⟨f,hf,R,hR⟩ := M.field_words (b:=b) (k:=l) B K hK (by omega) (by omega)
  obtain ⟨U,hU,hV,hW⟩ := pack_three P Q R (n:=3*width B n n L h) (by omega)
  refine ⟨U,?_,?_,?_⟩
  · intro J _ S z i j T C c j₀ x u v H₁ H₂ H₃ H₄ H₅ H₆ H₇
    exact hU (hP C c j₀ x u v H₁ H₂ H₃ H₄ H₅ H₆ H₇)
  · intro J _ x z H₁ H₂ H₃ v H₄
    exact hV (hQ x z H₁ H₂ H₃ v H₄)
  intro J I _ _ z u y y' x v i j H₁ H₂ H₃ H₄ H₅
  exact hW (hR z u y y' x v i j H₁ H₂ H₃ H₄ H₅)

#print axioms packed
end Plane
end Cyclic.Orders.Joint.Menu
end
