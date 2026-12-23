import OrdersReturnNearFourFirst

/-! Closure under joining two lift tuples and elementary affine
substitutions. The number of hidden coordinates is unchanged. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}


def front (r s : ℕ) : Vec (r+s) →ₗ[ℝ] Vec r := LinearMap.pi fun i => LinearMap.proj (i.castAdd s)
def back (r s : ℕ) : Vec (r+s) →ₗ[ℝ] Vec s := LinearMap.pi fun i => LinearMap.proj (i.natAdd r)

@[simp] lemma front_append (x : Vec r) (y : Vec s) : front r s (Fin.append x y) = x :=
  funext fun _ => Fin.append_left _ _ _
@[simp] lemma back_append (x : Vec r) (y : Vec s) : back r s (Fin.append x y) = y :=
  funext fun _ => Fin.append_right _ _ _

lemma join_lifts {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} (hz : Lifts n Z) (hy : Lifts l Y) :
    Lifts (n+l) (fun x => Fin.append (Z x) (Y x)) := by
  refine ⟨Nat.add_le_add hz.size hy.size,fun x i => ?_,fun i => ?_,?_⟩
  · cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hz.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    | right i =>
      rw [Fin.append_right]
      exact (hy.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hz.character i
    | right i => simpa only [Fin.append_right] using hy.character i
  · intro _
    apply GraphLift.ordered_regular.mpr
    refine (GraphLift.ordered_regular.mp hz.regular).combine
      (GraphLift.ordered_regular.mp hy.regular) le_rfl Fin.append ?_
    intro a b x y
    funext i
    cases i using Fin.addCases <;> simp

def insertions (P : BiAffine r s) (z : Vec r) (y : Vec s)
    (U : Vec m →ₗ[ℝ] ℝ) (V : Vec d →ₗ[ℝ] ℝ) (c : ℝ) : BiAffine (r+m) (s+d) where
  const := P.eval z y + c
  left := ((P.left + P.bil.flip y).comp (front r m)) + U.comp (back r m)
  right := ((P.right + P.bil z).comp (front s d)) + V.comp (back s d)
  bil := P.bil.compl₁₂ (front r m) (front s d)

lemma eval_insertions (P : BiAffine r s) (z : Vec r) (y : Vec s)
    (U : Vec m →ₗ[ℝ] ℝ) (V : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (x : Vec r) (a : Vec m) (t : Vec s) (b : Vec d) :
    (insertions P z y U V c).eval (Fin.append x a) (Fin.append t b) =
      P.eval (x+z) (t+y) + U a + V b + c := by
  simp only [insertions,BiAffine.eval,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.flip_apply,LinearMap.compl₁₂_apply,front_append,back_append,map_add]
  ring

variable [NeZero p]
structure Matched (n d : ℕ) (F : ZMod p → ZMod p → ℝ) where
  S : ZMod p → Prop
  pop : eps n ≤ pr S
  tag : ZMod p → ZMod p → Fin (2^n)
  r : ℕ
  s : ℕ
  Z : ZMod p → Vec r
  Y : ZMod p → Vec s
  hz : Lifts n Z
  hy : Lifts n Y
  U : Fin d → ℝ
  P : BiAffine r s
  Q : Fin d → BiAffine r s
  rep : ∀ a, S a → ∀ x y, tag a x = tag a y → ∃ e : Vec d,
    (∀ i, |e i| ≤ (2:ℝ)^n) ∧
    (∀ i, ∃ z : ℤ, e i - (Q i).eval (Z a) (Y x - Y y) = z) ∧
    F a x - F a y = P.eval (Z a) (Y x - Y y) + ∑ i, U i * e i

def ExactOn (n d : ℕ) (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ) :=
  ∃ S, (∀ x, S x → D x) ∧ eps n ≤ pr S ∧
    ∃ r s : ℕ, ∃ (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
      (P : BiAffine r s) (Q : Fin d → BiAffine r s),
      Lifts n Z ∧ Lifts n Y ∧ Represents n S q Z Y U P Q

lemma ExactOn.mono {D : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → ℝ}
    (h : ExactOn n d D q) (hl : n ≤ l) : ExactOn l d D q := by
  obtain ⟨S,hs,hp,r,s,Z,Y,U,P,Q,hZ,hY,hq⟩ := h
  refine ⟨S,hs,(eps_le hl).trans hp,r,s,Z,Y,U,P,Q,lift_up hZ hl,lift_up hY hl,?_⟩
  intro x y hx
  obtain ⟨e,he,hf,hg⟩ := hq _ _ hx
  exact ⟨e,fun i => (he i).trans (pow_le_pow_right₀ (by norm_num) hl),hf,hg⟩

#print axioms join_lifts
#print axioms eval_insertions
end PairProof
end Cyclic.Orders.NearFour
end
