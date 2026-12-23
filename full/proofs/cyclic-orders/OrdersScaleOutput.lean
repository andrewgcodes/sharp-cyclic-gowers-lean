import OrdersScaleMiddle

/-! Two ordinary affine terms paired with opposite integer
coordinates, and one function of the two coarse labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
variable {a b c i j k l h y z : ℕ}

structure Decomposition (π : Vec d →+ G) (cover : V →+ G) (x u : ZMod p → Coeff r)
    (P : ZMod p × ZMod p → Prop) (f : ZMod p → ZMod p → G)
    (v b c h z : ℕ) where
  left : Term p r b V
  right : Term p r c V
  D : ℕ
  pos : 1 ≤ D
  bound : D ≤ 2^h
  s : ℕ
  t : ℕ
  g : Coeff r → Coeff r → G
  E : ZMod p × ZMod p → Prop
  sub : ∀ e, E e → P e
  mass : eps v ≤ pr E
  close : ∀ i j, E (i,j) → Close π (2^z)
    (D • f i j - (cover (s • left.form x i j + t • right.form x j i) + g (u i) (u j)))

omit [NeZero p] in
lemma mult_bound {s t u q : ℕ} (hs : s ≤ 2^l) (ht : t ≤ 2^j) (hu : u ≤ 2^i)
    (hq : q ≤ 2^a) (hb : l+i+j+a ≤ h) : s*u*t*q ≤ 2^h := by
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs hu) ht) hq
  apply he.trans
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hb

theorem finish {S : ZMod p × ZMod p → Prop} (x u : ZMod p → Coeff r)
    (cover : V →+ G) (M : Term p r b V) (N : Term p r c V)
    (s t q z₁ : ℕ) (g : Coeff r → Coeff r → G)
    (X Y : ZMod p → ZMod p → G)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hq : 1 ≤ q) (hz₁ : 1 ≤ z₁)
    (hs' : s ≤ 2^l) (ht' : t ≤ 2^j) (hq' : q ≤ 2^a) (hz₁' : z₁ ≤ 2^i)
    (hb : l+i+j+a ≤ h) (he : max (l+j+a+k) (max (l+i+m) (i+j+y)) + 2 ≤ z)
    (hS : ∀ w, S w → P w) (hp : eps v ≤ pr S)
    (h₁ : ∀ x₀ y₀, S (x₀,y₀) →
      Close π (2^k) (z₁ • X x₀ y₀ - cover (M.form x x₀ y₀)))
    (h₂ : ∀ x₀ y₀, S (x₀,y₀) →
      Close π (2^m) (t • Y x₀ y₀ - cover (N.form x y₀ x₀)))
    (h₃ : ∀ x₀ y₀, S (x₀,y₀) → Close π (2^y)
      (s • (q • (f x₀ y₀-X x₀ y₀)-Y x₀ y₀) - g (u y₀) (u x₀))) :
    Nonempty (Decomposition π cover x u P f v b c h z) := by
  refine ⟨⟨M,N,s*z₁*t*q,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs hz₁) ht) hq,
    mult_bound hs' ht' hz₁' hq' hb, s*t*q,s*z₁,fun a b => (z₁*t) • g b a,S,hS,hp,?_⟩⟩
  intro x₀ y₀ hxy
  rw [map_add,map_nsmul,map_nsmul]
  exact collected (h₁ x₀ y₀ hxy) (h₂ x₀ y₀ hxy) (h₃ x₀ y₀ hxy) hq' hz₁' ht' hs' he

#print axioms finish
end Cyclic.Orders.Joint.Scale
end
