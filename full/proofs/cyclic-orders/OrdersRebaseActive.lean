import OrdersRebaseTaper

/-! When either taper is positive, both copies of the
clock displacement are literal. Undoing these small steps
accesses the old guard without the unrounded matrix. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {z : Vec (r+(b+1))} {δ : ℝ}
variable {θ η : ℝ} {lam₀ lam₁ : ℂ}
open Shear (PairGuard)
variable {S : Fin s → Vec b} {a' x' y' : Vec s} {z' : Vec (s+(b+1))}


theorem active (hb : b ≤ 2) (hB : 1 ≤ B) (ht : Taper u v θ η)
    (hg : PairGuard B x y x' y' lam₀ lam₁)
    (h : Admissible R a c x y u v z) (h' : Admissible S a' c x' y' u v z')
    (hz : ‖z‖ ≤ δ) (hz' : ‖z'‖ ≤ δ) (hd : δ < 1/8) (hp : 0 < θ ∨ 0 < η) :
    ‖(η:ℂ)*lam₁-(θ:ℂ)*lam₀‖ ≤ 32*B*δ ∧
    ((augment R a c y v - augment R a c x u = z ∧
      augment S a' c y' v - augment S a' c x' u = z') ∨ ‖(θ:ℂ)*lam₀‖ ≤ 32*B*δ) := by
  have hc := h.literal ht (hz.trans_lt hd) hp
  have hc' := h'.literal ht (hz'.trans_lt hd) hp
  obtain ⟨ha,_,hg'⟩ := hg
  obtain ⟨hw,he⟩ := hg' _ _ (h.original hc) (h'.original hc')
  have hd₀ := (norm_nonneg z).trans hz
  have hm : max ‖undoStep R z‖ ‖undoStep S z'‖ ≤ 2*δ :=
    max_le (undoStep_norm hb hz) (undoStep_norm hb hz')
  have hr := mul_le_mul_of_nonneg_left hm (zero_le_one.trans hB)
  have hθ := (ht.lip _ h.clock).trans
    (mul_le_mul_of_nonneg_left ((clock_norm z).trans hz) (by norm_num))
  refine ⟨(taper_variation ht.right ha).trans
    ((add_le_add (hw.trans hr) hθ).trans (taper_rate hB hd₀)),?_⟩
  rcases he with ⟨hm,hm'⟩|hs
  · exact Or.inl ⟨h.exact_step (by linarith) hc hm,h'.exact_step (by linarith) hc' hm'⟩
  exact Or.inr ((taper_shrink ht.left lam₀).trans ((hs.trans hr).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 8*δ)).trans (taper_rate hB hd₀))))

#print axioms active

end Cyclic.Orders.Joint.Rebase
end
