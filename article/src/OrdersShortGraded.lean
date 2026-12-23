import OrdersShortHomogeneous

/-! The associated graded law is obtained at parameter zero. Its
associativity follows by continuity from conjugating multiplication
by the invertible dilations at nonzero parameters. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
open Filter Topology

structure Graded (G : Model d) where
  op : Vec d → Vec d → Vec d
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  ordered : ∀ x y, (∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) → op x y = x+y
  law : ∀ i, Cross G.w (G.w i) (fun x y => op x y i - (x i + y i))
  rem : ∀ i, Cross G.w (G.w i-1) (fun x y => G.mul x y i - op x y i)
  hom : ∀ t x y, op (dil G t x) (dil G t y) = dil G t (op x y)
  cont : Continuous (Function.uncurry op)

lemma limit_zero {f g : ℝ → Vec d} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, t ≠ 0 → f t = g t) : f 0 = g 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0:ℝ))
    hf.continuousWithinAt.tendsto hg.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

theorem graded_exists (G : Model d) : Nonempty (Graded G) := by
  choose u hu using fun i => exists_scaling (G.law i)
  let M := fun (t : ℝ) (x y : Vec d) (i : Fin d) => x i + y i + u i t x y
  have hm : Continuous (fun p : ℝ × Vec d × Vec d => M p.1 p.2.1 p.2.2) := by
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp continuous_snd.fst).add
      ((continuous_apply i).comp continuous_snd.snd)).add (hu i).cont
  have he (t : ℝ) (ht : t ≠ 0) (x y : Vec d) :
      M t x y = dil G t (G.mul (dil G t⁻¹ x) (dil G t⁻¹ y)) := by
    funext i
    unfold M
    rw [(hu i).eval _ ht]
    simp only [dil,inv_pow]
    field_simp
    ring
  have hc (x y : ℝ → Vec d) (hx : Continuous x) (hy : Continuous y) :
      Continuous (fun t => M t (x t) (y t)) := hm.comp (continuous_id.prodMk (hx.prodMk hy))
  refine ⟨M 0,?_,?_,?_,?_,?_,hm.comp (continuous_const.prodMk continuous_id)⟩
  · intro x y z
    apply limit_zero (f := fun t => M t (M t x y) z) (g := fun t => M t x (M t y z))
      (hc _ _ (hc _ _ continuous_const continuous_const) continuous_const)
      (hc _ _ continuous_const (hc _ _ continuous_const continuous_const))
    intro t ht
    simp only [he t ht,dil_cancel G ht,G.assoc]
  · intro x y h
    apply limit_zero (f := fun t => M t x y) (g := fun _ => x+y)
      (hc _ _ continuous_const continuous_const) continuous_const
    intro t ht
    have h' : ∀ i j, dil G t⁻¹ x i ≠ 0 → dil G t⁻¹ y j ≠ 0 → i ≤ j := by
      intro i j hi hj
      exact h i j (fun hx => hi (by simp [dil,hx])) (fun hy => hj (by simp [dil,hy]))
    rw [he _ ht,G.ordered _ _ h']
    ext i
    simp only [dil,Pi.add_apply,inv_pow,mul_add,mul_inv_cancel_left₀ (pow_ne_zero _ ht)]
  · intro i
    simp only [M,add_sub_cancel_left]
    exact (hu i).top
  · intro i
    convert (hu i).rem using 1
    funext x y
    unfold M
    ring
  · intro t x y
    funext i
    unfold M
    rw [(hu i).hom]
    simp only [dil,mul_add]

#print axioms graded_exists
end Cyclic.Orders.Nil.Balance
end
