import OrdersControlNearFourCharts

/-! Both directions of the clock embedding have polynomial bounds.
The inverse reads only old edges and a single clock entry. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Pattern ι} {m : ℕ} [NeZero m]
    {B : ℝ} (h : Budget P m B)
include h

theorem Budget.forward : Bound B 513 (hom P m).toFun := by
  refine coords_bound (a := 128) h.target h.four (Y := image P m) fun q u v => ?_
  have hu : u.2.val ≤ 3 := by have := u.2.isLt; omega
  have hv : v.2.val ≤ 3 := by have := v.2.isLt; omega
  apply Bound.newton (a := 125) (f := fun x => row P (tick (P.model m) x) (family P m x) q u v.1)
    _ h.four hv
  intro n hn
  have hr : Bound B 5 (tick (P.model m)) :=
    (h.jet.encode h.four (Bound.identity h.four)).get (key (P.model m) none)
  have ht := ((Bound.number h.four (n := n) (by omega)).mono h.four (by decide : 1 ≤ 5)).add
    hr h.four
  have hz := ht.binomial (by decide) h.four hu
  have hw := entry_bound h.base h.four (at_time (P.step m) h.four h.jet n hn) q u.1 v.1
  exact hz.mul hw h.four

lemma Budget.path_bound (n : ℕ) (hn : n ≤ 3) :
    Bound B 93 (fun x => path P m x n) := by
  refine coords_bound (a := 23) h.base h.four (Y := fun x => sample P m x n)
    fun q i j => ?_
  refine Bound.sum (a := 22) (z := fun (k : Fin (4-P.wt j)) x =>
    (raised P).matrix m x q (origin P i) ⟨j,k⟩ * bin k n) (fun k => ?_) h.four (by omega)
  have hu := entry_bound h.target h.four (Bound.identity h.four) q (origin P i) ⟨j,k⟩
  exact hu.mul ((Bound.number h.four (n := n) (by omega)).binomial le_rfl h.four
    (n := k.val) (by omega)) h.four

theorem Budget.backward (i : ι) (hi : P.wt i < 3) : Bound B 385 (extract P m i hi) := by
  have ht : Bound B 5 (time P m i hi) :=
    entry_bound h.target h.four (Bound.identity h.four) 0 (clockRow P i hi) (origin P i)
  have hp := pack_control (P.step m) h.four (ht.mono h.four (by decide : 5 ≤ 93))
    (v := path P m) h.path_bound
  exact h.jet.decode h.four hp

theorem Budget.retraction (i : ι) (hi : P.wt i < 3) :
    Tri.Retraction (hom P m) (extract P m i hi) :=
  ⟨h.forward.smooth.continuous,(h.backward i hi).smooth,
    extract_hom P m i hi,extract_integral P m i hi⟩

def loss := Tri.Quant.cost 513

theorem Budget.inverse (hP : ∃ i, P.wt i < 3) (x y) (z : Wide P m)
    (hz : ‖z‖ ≤ (B^loss)⁻¹) (he : (Target P m).EquivMod
      ((Target P m).mul z ((hom P m).toFun x)) ((hom P m).toFun y)) :
    (Source P m).dist x y ≤ B^loss * ‖z‖ := by
  obtain ⟨i,hi⟩ := hP
  have hr := h.retraction i hi
  have hb := h.four
  exact Tri.Quant.inverse_bound (by linarith : 2 ≤ B)
    (h.target.chart.mono (le_self_pow₀ (by linarith) (by decide : 513 ≠ 0)))
    (show (Target P m).step ≤ 513 by rw [Target,Pattern.step]; decide)
    (h.forward.box (hom P m).zero)
    (((h.backward i hi).mono hb (by decide : 385 ≤ 513)).box hr.zero) hr hz he

#print axioms Budget.retraction
#print axioms Budget.inverse
end Clock
end Cyclic.Orders.NearFour
end
