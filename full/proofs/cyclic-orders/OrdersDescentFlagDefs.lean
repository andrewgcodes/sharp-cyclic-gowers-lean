import OrdersFlagDefs
import OrdersDescentExactFourStates

/-! The projected tuple and its joint alphabet. Both linear maps
act on actual real lifts; the input to their small-shift identities
is the centered tuple of the very same underlying frequencies. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m d n M : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {W : ℝ}

structure Projected (n M : ℕ) (γ : Fin m → ZMod p) (χ : Fin d → ZMod p)
    (Z : ZMod p → Vec m) (W : ℝ) where
  k : ℕ
  freq : Fin k → ZMod p
  lift : ZMod p → Vec k
  lifts : Lifts n lift
  char : ∀ x, Congruent freq x (lift x)
  corr : ZMod p → ZMod p → Vec k
  integer : ∀ s h, Nil.integral (corr s h)
  card : (Cube.values (Function.uncurry corr)).card ≤ 2^n
  bound : ∀ s h, ‖corr s h‖ ≤ (2:ℝ)^n
  vis : Vec k →ₗ[ℝ] Vec m
  act : Vec k →ₗ[ℝ] Vec m
  edge_vis : ∀ s h, vis (lift h + corr s h) = edge Z s h
  blocks : ∀ s h, Cubic.Blocks (smallActive γ χ W) M (act (lift h + corr s h))
  shift : ∀ y, Bohr γ (eps n) y → Bohr χ (eps n) y →
    vis (centered freq y) = centered γ y ∧ act (centered freq y) = centered γ y ∧
      ‖centered freq y‖ ≤ (2:ℝ)^n * max ‖centered γ y‖ ‖centered χ y‖

namespace Projected
variable (P : Projected n M γ χ Z W)

theorem edge_char (s h) : Congruent P.freq h (P.lift h + P.corr s h) := by
  intro i
  obtain ⟨a,ha⟩ := P.char h i
  obtain ⟨b,hb⟩ := P.integer s h i
  exact ⟨a+b,by rw [Pi.add_apply,Int.cast_add,←ha,←hb]; ring⟩

theorem edge_bound (s h) : ‖P.lift h + P.corr s h‖ ≤ (2:ℝ)^(n+1) := by
  rw [pow_succ,mul_two]
  exact norm_add_le_of_le (Guard.bound P.lifts h) (P.bound s h)

theorem tuple_card {r : ℕ} (s : Fin r → ZMod p) :
    (Cube.values (fun h : Fin r → ZMod p => fun i => P.corr (s i) (h i))).card ≤ 2^(n*r) := by
  let _ : DecidableEq (Fin r → Vec P.k) := Classical.typeDecidableEq _
  let S := Cube.values (Function.uncurry P.corr)
  let read (v : Fin r → ↥S) : Fin r → Vec P.k := fun i => v i
  have hs : Cube.values (fun h : Fin r → ZMod p => fun i => P.corr (s i) (h i)) ⊆
      Finset.univ.image read := by
    intro x hx
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨fun i => ⟨_,Cube.value_mem _ (s i,h i)⟩,Finset.mem_univ _,rfl⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left P.card _

end Projected

def MakeProjected : Prop :=
  ∀ {n M u q p m d : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {W : ℝ},
    2 ≤ n → u ≤ n → q ≤ n → Projection γ χ u q ((2:ℝ)^n) W M →
    Lifts n Z → (∀ x, Congruent γ x (Z x)) →
      Nonempty (Projected (20*n) M γ χ Z W)

#print axioms Projected.tuple_card
end Cyclic.Orders.Flag
end
