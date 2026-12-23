import OrdersArrayLiftTranslate

/-! The two products agree modulo the sum of the input
levels. A common right translation then puts their group
commutator at that same level. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {l : ℕ} {f g : Sample m → ℝ}
variable {X X' Y : Sample m → Vec d}


theorem swap_error (G : Model d) (hx : Filtered G.w i X) (hy : Filtered G.w j Y) :
    Filtered G.w (i+j) (fun z => G.mul (X z) (Y z) - G.mul (Y z) (X z)) := by
  intro a
  have hr := mixed_layer G hy hx a
  rw [Nat.add_comm j i] at hr
  exact ((mixed_layer G hx hy a).sub hr).congr fun z => by
    simp only [Pi.sub_apply,Pi.add_apply]
    ring

theorem filtered_comm (G : Model d) (hx : Filtered G.w i X) (hy : Filtered G.w j Y) :
    Filtered G.w (i+j) (fun z => G.comm (X z) (Y z)) := by
  have hx₀ := hx.drop (Nat.zero_le _)
  have hy₀ := hy.drop (Nat.zero_le _)
  have hxy := filtered_mul G hx₀ hy₀
  have hyx := filtered_mul G hy₀ hx₀
  have he := right_change G hxy hyx (filtered_inv G hyx) (swap_error G hx hy)
  simpa only [Model.comm,Model.mul_inv,sub_zero] using he

lemma Depth.vanish (hf : Depth i k f) (h : k < i) : ∀ z, f z = 0 := by
  obtain ⟨P,hp,he⟩ := hf
  have hz : P = 0 := hp.resolve_right (by omega)
  exact fun z => by rw [← he,hz,map_zero]

theorem filtered_end (G : Model d) (hx : Filtered G.w (G.step+1) X) :
    X = 0 := by
  funext z a
  exact (hx a).vanish (Nat.lt_succ_of_le (G.degree a)) z

#print axioms swap_error
#print axioms filtered_comm
#print axioms Depth.vanish
#print axioms filtered_end

end Cyclic.Orders.Joint.ArrayLift
end
