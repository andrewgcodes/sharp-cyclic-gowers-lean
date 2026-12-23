import OrdersRebaseTiny

/-! The same two affine tuples and the same weight work
on all moduli. In the small case even the full function
fits on one clock with both phase forms zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm GuardedPair Based value)
open Gowers
open NearFour (blockIndex)
variable {N p n C P : ℕ} [NeZero N] {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {w : ZMod p → ℂ}
open Sharp (eps)


theorem small_normal (C n : ℕ) (hN : N < 16) {f : ZMod N → ℂ} (hf : Bdd f) :
    NormalForm C n f := by
  have hp : (1:ℝ) ≤ 2^(C*n) := one_le_pow₀ (by norm_num)
  have hlo : 1 ≤ 64*(2:ℝ)^(C*n) := by linarith
  have hB : 2*(N:ℝ) ≤ 64*(2:ℝ)^(C*n) := by
    have ha : (N:ℝ) < 16 := by exact_mod_cast hN
    linarith
  have ha : AffineLift (fun x : ZMod N => singleTime x) := fun x y _ => AffineLift.clock x y
  have hc : Shear.HasClock (fun x : ZMod N => singleTime x) :=
    ⟨0,fun x => ⟨0,by rw [Int.cast_zero,add_zero]; rfl⟩⟩
  have hb : ∀ x : ZMod N, ‖singleTime x‖ ≤ 64*(2:ℝ)^(C*n) :=
    fun x => (single_bound x).trans hlo
  refine ⟨1,by omega,1,by omega,singleTime,singleTime,f,0,0,
    ⟨hlo,ha,ha,hc,hb,hb,single_guard hB hf⟩,hc,?_⟩
  funext x
  simp [value,e]

theorem normal_every (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) [NeZero N],
    ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ U 4 f →
    ∃ g, NormalForm C n g ∧ Bdd g ∧ eps (max (A+2) C*n) ≤ corr f g := by
  obtain ⟨C,hC,H⟩ := Seed.finite_charts A
  refine ⟨C,hC,?_⟩
  intro n hn N _ f hf hu
  obtain ⟨g,hg,hb,hcorr⟩ := H n hn N f hf hu
  refine ⟨g,?_,hb,hcorr⟩
  rcases hg with h|h
  · exact small_normal C n h.1 hb
  exact pulled_normal h

#print axioms small_normal
#print axioms normal_every

end Cyclic.Orders.Joint.Rebase
end
