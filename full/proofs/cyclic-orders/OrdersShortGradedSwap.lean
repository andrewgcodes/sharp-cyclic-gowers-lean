import OrdersShortGradedLaw

/-! The cost of swapping two entries is independent of the surrounding
word when the two products agree modulo a layer where the functional is
already additive. This makes the swap cost separately additive. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Graded
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
variable {M : Graded G} {F : Vec d →ₗ[ℝ] ℝ} {x y : Vec d}

def Stable (M : Graded G) (F : Vec d →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ x y, G.level n x →
    F (M.op x y) = F x + F y ∧ F (M.op y x) = F y + F x

def swap (M : Graded G) (F : Vec d →ₗ[ℝ] ℝ) (x y : Vec d) :=
  F (M.op x y) - F (M.op y x)

lemma Stable.left (h : M.Stable F n) (he : G.Agree n x y) (z : Vec d) :
    F (M.op z x) - F (M.op z y) = F x - F y := by
  obtain ⟨u,hu,rfl⟩ := M.right_factor he
  rw [← M.assoc,(h u _ hu).2,(h u _ hu).2]
  ring

lemma Stable.right (h : M.Stable F n) (he : G.Agree n x y) (z : Vec d) :
    F (M.op x z) - F (M.op y z) = F x - F y := by
  obtain ⟨u,hu,rfl⟩ := M.left_factor he
  rw [M.assoc,(h u _ hu).1,(h u _ hu).1]
  ring

lemma Stable.swap_prod (h : M.Stable F n) {z : Vec d}
    (hx : G.Agree n (M.op x z) (M.op z x))
    (hy : G.Agree n (M.op y z) (M.op z y)) :
    M.swap F (M.op x y) z = M.swap F x z + M.swap F y z := by
  have h₁ := h.right hx y
  have h₂ := h.left hy x
  unfold swap
  simp only [M.assoc] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma Stable.prod_swap (h : M.Stable F n) {z : Vec d}
    (hx : G.Agree n (M.op x z) (M.op z x))
    (hy : G.Agree n (M.op y z) (M.op z y)) :
    M.swap F z (M.op x y) = M.swap F z x + M.swap F z y := by
  have ht := h.swap_prod hx hy
  unfold swap at ht ⊢
  linarith only [ht]

lemma continuous_axis (i : Fin d) : Continuous (fun t => axis i t) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · subst j; simp only [axis_self]; exact continuous_id
  simp only [axis,if_neg he]
  exact continuous_const

lemma continuous_swap {A : Type} [TopologicalSpace A] (M : Graded G) (F : Vec d →ₗ[ℝ] ℝ)
    {f g : A → Vec d} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => M.swap F (f t) (g t)) :=
  (F.continuous_of_finiteDimensional.comp (M.cont.comp (hf.prodMk hg))).sub
    (F.continuous_of_finiteDimensional.comp (M.cont.comp (hg.prodMk hf)))

lemma continuous_additive {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ s t, f (s+t) = f s + f t) (t : ℝ) : f t = t * f 1 := by
  let A := (AddMonoidHom.mk' f h).toRealLinearMap hc
  change A t = t • A 1
  rw [← map_smul,smul_eq_mul,mul_one]

lemma Stable.swap_axis (h : M.Stable F (n+1)) (i j : Fin d) (hi : n ≤ G.w i)
    (s t : ℝ) :
    M.swap F (axis i s) (axis j t) =
      s * (t * M.swap F (axis i 1) (axis j 1)) := by
  have hc (a b : ℝ) : G.Agree (n+1) (M.op (axis i a) (axis j b)) (M.op (axis j b) (axis i a)) :=
    M.commute_mod (G.axis_level i _) (G.axis_level j _) (by have := G.positive j; omega)
  have hd (a b : ℝ) : G.Agree (n+1) (M.op (axis j b) (axis i a)) (M.op (axis i a) (axis j b)) :=
    fun k hk => (hc a b k hk).symm
  have h₁ : M.swap F (axis i s) (axis j t) = s * M.swap F (axis i 1) (axis j t) := by
    refine continuous_additive (f := fun u => M.swap F (axis i u) (axis j t))
      (M.continuous_swap F (continuous_axis i) continuous_const) ?_ s
    intro a b
    rw [← M.axis_add]
    exact h.swap_prod (hc a t) (hc b t)
  rw [h₁]
  apply congrArg (s * ·)
  refine continuous_additive (f := fun u => M.swap F (axis i 1) (axis j u))
    (M.continuous_swap F continuous_const (continuous_axis j)) ?_ t
  intro a b
  rw [← M.axis_add]
  exact h.prod_swap (hd 1 a) (hd 1 b)

#print axioms Stable.swap_axis
end Cyclic.Orders.Nil.Balance.Graded
end
