import OrdersScaleExact

/-! A lifted row term evaluated only at integer fine coordinates.
The error budget includes the contraction by all long coordinate
values. -/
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
variable {a b j : ℕ}

structure Term (p r b : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] where
  l : ℕ
  Z : ZMod p → Vec l
  lifts : Lifts b Z
  c : Fin r → V
  linear : Vec l →ₗ[ℝ] (Fin r → V)

def Term.form (M : Term p r b V) (u : ZMod p → Coeff r) (x y : ZMod p) :=
  evaluate (u y) (M.c + M.linear (M.Z x))

def project (r : ℕ) (cover : V →+ G) : (Fin r → V) →+ (Fin r → G) where
  toFun x := cover ∘ x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [Module ℝ V] in
lemma onto (r : ℕ) {cover : V →+ G} (hs : Function.Surjective cover) :
    Function.Surjective (project r cover) := by
  intro g
  choose u hu using fun i => hs (g i)
  exact ⟨u,funext hu⟩

omit [NeZero p] in
lemma Term.evaluate (M : Term p r b V) (cover : V →+ G)
    (u : ZMod p → Coeff r) (x y : ZMod p) :
    cover (M.form u x y) = Joint.Scale.evaluate (u y)
      (project r cover (M.c + M.linear (M.Z x))) := by
  simp [form,Joint.Scale.evaluate,project,map_sum,map_zsmul]

theorem contract (hK : 2 ≤ K) (hC : K^7 ≤ C)
    {q : ℕ} (cover : V →+ G) (M : Term p r b V)
    {s : ZMod p} (he : Close (bundle π A.weight) (2^j)
      (q • A.pack (F s) - project r cover (M.c + M.linear (M.Z s)))) (t : ZMod p)
    (ha : (r:ℝ)*((((K^2)^10:ℕ):ℝ)*2^j) ≤ 2^a) :
    Close π (2^a) (q • F s (A.fine t) - cover (M.form A.fine s t)) := by
  have h := apply_close (A.weight_pos hK hC) (by positivity) (B:=(K^2)^10)
    (x:=A.fine t) (A.parts.small t) he
  rw [Fintype.card_fin,map_sub,map_nsmul,A.pack_apply,← Term.evaluate] at h
  exact h.mono ha

#print axioms contract
end Cyclic.Orders.Joint.Scale
end
