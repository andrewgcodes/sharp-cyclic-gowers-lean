import OrdersCoordGeometry

/-! A continuous scalar cocycle that vanishes on ordered products.
Assuming vanishing on the next filtration layer, the skew part of
the cocycle is additive on pairs involving the current layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Rigidity
open Finset
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ} {G H : Model d} {f : Vec d → Vec d → ℝ}

structure Cocycle (G : Model d) (f : Vec d → Vec d → ℝ) : Prop where
  assoc : ∀ x y z, f x y + f (G.mul x y) z = f y z + f x (G.mul y z)
  ordered : ∀ x y, (∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) → f x y = 0
  cont : Continuous (Function.uncurry f)
  unit : ∀ i j, f (axis i 1) (axis j 1) - f (axis j 1) (axis i 1) =
    f (G.comm (axis i 1) (axis j 1)) (G.mul (axis j 1) (axis i 1))

def Both (f : Vec d → Vec d → ℝ) (x : Vec d) : Prop :=
  ∀ y, f x y = 0 ∧ f y x = 0

def Stable (G : Model d) (f : Vec d → Vec d → ℝ) (n : ℕ) : Prop :=
  ∀ x, G.level n x → Both f x

def swap (f : Vec d → Vec d → ℝ) (x y : Vec d) := f x y - f y x

variable {x y z : Vec d}

lemma Cocycle.zero (hf : Cocycle G f) : Both f 0 := by
  intro y
  exact ⟨hf.ordered _ _ (by simp),hf.ordered _ _ (by simp)⟩

lemma Both.mul (hf : Cocycle G f) (hx : Both f x) (hy : Both f y) : Both f (G.mul x y) := by
  intro z
  exact ⟨by simpa only [(hx _).1,(hy _).1,zero_add] using hf.assoc x y z,
    by simpa only [(hx _).2,(hy _).2,zero_add] using (hf.assoc z x y).symm⟩

lemma reorder (G : Model d) (x y : Vec d) :
    G.mul (G.comm x y) (G.mul y x) = G.mul x y := by
  rw [Model.comm,G.inv_mul_cancel_right]

namespace Cocycle
variable (hf : Cocycle G f)
include hf

lemma right (h : Stable G f n) (ha : G.Agree n x y) (z : Vec d) :
    f x z = f y z := by
  let c := G.mul x (G.inv y)
  have hc : G.level n c := by
    have he := G.mul_agree ha (y := G.inv y) (y' := G.inv y) (fun _ _ => rfl)
    rw [G.mul_inv] at he
    exact he
  have h1 := hf.assoc c y z
  rwa [show G.mul c y = x from G.inv_mul_cancel_right _ _,(h c hc _).1,(h c hc _).1,
    zero_add,add_zero] at h1

lemma left (h : Stable G f n) (ha : G.Agree n x y) (z : Vec d) :
    f z x = f z y := by
  let c := G.mul (G.inv y) x
  have hc : G.level n c := by
    have he := G.mul_agree (x := G.inv y) (x' := G.inv y) (fun _ _ => rfl) ha
    rw [G.inv_mul] at he
    exact he
  have h1 := hf.assoc z y c
  rw [show G.mul y c = x from G.mul_inv_cancel _ _,(h c hc _).2,(h c hc _).2,
    add_zero,zero_add] at h1
  exact h1.symm

lemma swap_prod (h : Stable G f n)
    (hx : G.Agree n (G.mul x z) (G.mul z x)) (hy : G.Agree n (G.mul y z) (G.mul z y)) :
    swap f (G.mul x y) z = swap f x z + swap f y z := by
  have h1 := hf.assoc x y z
  have h2 := hf.assoc x z y
  have h3 := hf.assoc z x y
  have h4 := hf.right h hx y
  have h5 := hf.left h hy x
  unfold swap
  linarith only [h1,h2,h3,h4,h5]

lemma prod_swap (h : Stable G f n)
    (hx : G.Agree n (G.mul x z) (G.mul z x)) (hy : G.Agree n (G.mul y z) (G.mul z y)) :
    swap f z (G.mul x y) = swap f z x + swap f z y := by
  have h1 := hf.swap_prod h hx hy
  unfold swap at h1 ⊢
  linarith only [h1]

omit hf in
lemma commute_mod (hx : G.level n x) (y : Vec d) :
    G.Agree (n+1) (G.mul x y) (G.mul y x) := by
  intro i hi
  rw [G.mul_low hx (G.level_one _) i hi,G.mul_low (G.level_one _) hx i (by omega),add_comm]

omit hf in
lemma continuous_axis (i : Fin d) : Continuous (axis i) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · subst j; simp only [axis_self]; exact continuous_id
  simp only [axis,if_neg he]
  exact continuous_const

omit hf in
lemma continuous_additive {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ s t, g (s+t) = g s + g t) (t : ℝ) : g t = t * g 1 := by
  let A := (AddMonoidHom.mk' g h).toRealLinearMap hc
  change A t = t • A 1
  rw [← map_smul,smul_eq_mul,mul_one]

lemma swap_axis (h : Stable G f (n+1)) (i j : Fin d) (hi : n ≤ G.w i) (s t : ℝ) :
    swap f (axis i s) (axis j t) = 0 := by
  have hc (a b : ℝ) : G.Agree (n+1) (G.mul (axis i a) (axis j b)) (G.mul (axis j b) (axis i a)) :=
    commute_mod (G.level_mono hi (G.axis_level _ _)) _
  have hd (a b : ℝ) : G.Agree (n+1) (G.mul (axis j b) (axis i a)) (G.mul (axis i a) (axis j b)) :=
    fun k hk => (hc a b k hk).symm
  have h1 : swap f (axis i s) (axis j t) = s * swap f (axis i 1) (axis j t) := by
    refine continuous_additive (g := fun u => swap f (axis i u) (axis j t)) ?_ ?_ s
    · exact (hf.cont.comp ((continuous_axis i).prodMk continuous_const)).sub
        (hf.cont.comp (continuous_const.prodMk (continuous_axis i)))
    intro a b
    rw [← G.mul_axis]
    exact hf.swap_prod h (hc a t) (hc b t)
  have h2 : swap f (axis i 1) (axis j t) = t * swap f (axis i 1) (axis j 1) := by
    refine continuous_additive (g := fun u => swap f (axis i 1) (axis j u)) ?_ ?_ t
    · exact (hf.cont.comp (continuous_const.prodMk (continuous_axis j))).sub
        (hf.cont.comp ((continuous_axis j).prodMk continuous_const))
    intro a b
    rw [← G.mul_axis]
    exact hf.prod_swap h (hd 1 a) (hd 1 b)
  have hh := G.level_comm (G.level_mono hi (G.axis_level i 1)) (G.level_one (axis j 1))
  rw [h1,h2,swap,hf.unit,(h _ hh _).1,mul_zero,mul_zero]

#print axioms swap_prod
#print axioms swap_axis
end Cocycle
end Cyclic.Orders.Nil.Lower.Rigidity
