import OrdersRectifyFold

/-! Average the small folded defects in the real cover. The
correction preserves the endpoint and the argument works with
any abelian target, without choosing roots in that target. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X : Type} [AddCommGroup X] [Fintype X]

lemma average {D : ℝ} {W : Submodule ℝ E} {z : X → X → E} (hz : ∀ x y, ‖z x y‖ ≤ D)
    (he : ∀ x y a, z x (y+a)+z y a-z (x+y) a-z x y ∈ W) :
    ∃ c : X → E, (∀ x, ‖c x‖ ≤ D) ∧
      ∀ x y, c x+c y-c (x+y)-z x y ∈ W := by
  let c := fun x => (Fintype.card X:ℝ)⁻¹ • ∑ y, z x y
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨c,?_,?_⟩
  · intro x
    unfold c
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun y _ => hz x y)).trans_eq (by simp))
  intro x y
  have ht : (∑ a, z x (y+a)) = ∑ a, z x a := Equiv.sum_comp (Equiv.addLeft y) (z x)
  have hw := W.smul_mem (Fintype.card X:ℝ)⁻¹
    (W.sum_mem (t:=univ) fun i _ => he x y i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,ht,sum_const,card_univ,
    smul_sub,smul_sub,smul_add,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne'] at hw
  exact hw


theorem primitive (h : Long π L) (e : X → X → G)
    (hR : 4*R ≤ L) (ha : ∀ x y, Close π R (e x y))
    (he : ∀ x y z, e x (y+z)+e y z-e (x+y) z-e x y = 0) :
    ∃ c : X → E, (∀ x, ‖c x‖ ≤ R) ∧ ∀ x y, e x y = π (c x)+π (c y)-π (c (x+y)) := by
  unfold Close at ha
  choose z hz hh using ha
  have hd (x y a) : z x (y+a)+z y a-z (x+y) a-z x y ∈ h.W := by
    apply h.short
    · apply (norm_sub_le _ _).trans
      linarith [norm_sub_le (z x (y+a)+z y a) (z (x+y) a),
        norm_add_le (z x (y+a)) (z y a),hz x (y+a),hz y a,hz (x+y) a,hz x y]
    rw [map_sub,map_sub,map_add,hh,hh,hh,hh,he]
  obtain ⟨c,hc,h'⟩ := average hz hd
  refine ⟨c,hc,fun x y => ?_⟩
  have H := h.kill _ (h' x y)
  rw [map_sub,map_sub,map_add,hh,sub_eq_zero] at H
  exact H.symm

theorem correct [NeZero M] (h : Long π L) (f : ℕ → G) (hf : f 0 = 0)
    (hR : 8*R ≤ L) (ha : ∀ i j, i+j ≤ M → Close π R (f i+f j-f (i+j))) :
    ∃ g : ZMod M → G, (∀ x, Close π (R+R) (f x.val-g x)) ∧
      ∀ x y, g x+g y = g (x+y)+wrap x y • f M := by
  obtain ⟨c,hc,he⟩ := primitive h (fold f) (by linarith : 4*(R+R) ≤ L)
    (fold_small f hf ha) (cocycle f)
  refine ⟨fun x => f x.val - π (c x),fun x => ⟨_,hc x,(sub_sub_cancel _ _).symm⟩,?_⟩
  intro x y
  have H := he x y
  unfold fold at H
  change f x.val - π (c x) + (f y.val - π (c y)) =
    f (x+y).val - π (c (x+y)) + wrap x y • f M
  rw [sub_add_sub_comm,sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp H)]
  abel

#print axioms correct
end Cyclic.Orders.Joint.Rectify
end
