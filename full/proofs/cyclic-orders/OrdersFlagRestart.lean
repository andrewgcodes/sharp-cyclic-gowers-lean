import OrdersNetworkFlag
import OrdersUnitsFlagBlur
import OrdersBracketFlagRestart
import OrdersShortFlagObs
import OrdersFibreExactFour
import OrdersPeel

/-! The last smoothing uses the frequency box itself. A single
abelian readout, tested at affine restrictions of one common slope,
restarts the ordinary norm. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

private theorem size_bound {A t d r : ℕ} (ht : 2 ≤ t) (hd : d ≤ A*t^(2*r)) :
    d ≤ 2^((A+2*r)*t^2) := by
  have h := Nat.mul_le_mul (Nat.lt_two_pow_self (n := A)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le (2*r))
  apply hd.trans
  apply h.trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul, mul_comm t (2*r)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

theorem box_restart (r : ℕ) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {t p d : ℕ} [Fact (Nat.Prime p)], 2 ≤ t → r+1 < p →
      d ≤ A*t^(2*r) → ∀ {f : ZMod p → ℂ} {W : Fin d → ZMod p}, Bdd f →
      eps (A*t^2) ≤ (𝔼 h : X p r, ∑ ξ ∈ univ.filter (InBox W (A*t^2)), ‖hat (der f h) ξ‖^4) →
      ∃ v : ZMod p → ℂ, Bdd v ∧ Observation (r+1) 1 d (C*t^2) v ∧
        eps (C*t^2) ≤ U (r+1) (fun x => f x * v x) := by
  obtain ⟨B,_,sm⟩ := smooth_pairing r
  let J := A + 2*r + 1
  let C := 25*J + blurCost (r+1) + B*A*copiesDiag (r+1)
  refine ⟨C,by unfold C J; omega,?_⟩
  intro t p _ _ ht hp hd f W hf hm
  have ht' : 2 ≤ t^2 := ht.trans (Nat.le_self_pow (by decide) _)
  have hn : 2 ≤ A*t^2 := ht'.trans (Nat.le_mul_of_pos_left _ ha)
  have hbits : A*t^2+1 ≤ J*t^2 := by
    unfold J
    rw [add_mul,one_mul,add_mul]
    omega
  have hd' : _ ≤ 2^(J*t^2) :=
    (size_bound ht hd).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right (t^2) (Nat.le_succ _)))
  have hw := ProductKernel.good_kernel (by omega : 2 ≤ J*t^2) hd' W
  let P := univ.filter (InBox W (A*t^2))
  have high (ξ) (hξ : InBox W (A*t^2+1) ξ) :
      1/2 ≤ ‖𝔼 y, (ProductKernel.kernel W (J*t^2) y : ℂ)*chi ξ y‖ :=
    (hw.high ξ (box_mono hξ hbits)).trans (Complex.re_le_norm _)
  obtain ⟨c,hc⟩ := sm (by omega : 1 ≤ A*t^2) hf P hm _ (fun x => (hw.pos x).le) hw.mean
    (by
      intro ξ hξ
      obtain ⟨a,ha',b,hb',rfl⟩ := mem_sub.mp hξ
      exact high _ (box_sub (mem_filter.mp ha').2 (mem_filter.mp hb').2))
    (fun ξ hξ => high ξ (box_mono (mem_filter.mp hξ).2 (Nat.le_succ _)))
  let g := fun h => conj (blur (ProductKernel.kernel W (J*t^2)) (avg f) (h+c))
  obtain ⟨a,b,hU⟩ := diagonal_restart (by omega : 1 ≤ r+1) hp hf g
  obtain ⟨hv,hL⟩ := blur_diagonal hw (BoxSmooth.avg_bdd hf) c a b
  refine ⟨diagProduct g a b,hv,?_,?_⟩
  · have H := observe_bohr (fun i => W i * commonSlope (r+1)) (by omega : 1 ≤ r+1) hL
    apply H.mono le_rfl le_rfl
    calc
      _ ≤ 25*J*t^2 + blurCost (r+1)*t^2 := by
        rw [Nat.mul_assoc 25]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega : 0 < t^2)) _
      _ ≤ C*t^2 := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · apply le_trans _ hU
    apply le_trans _ (pow_le_pow_left₀ (eps_pos _).le hc (copiesDiag (r+1)))
    rw [← eps_pow]
    apply eps_le
    rw [← Nat.mul_assoc, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (show B*A*copiesDiag (r+1) ≤ C by unfold C; omega)

#print axioms box_restart
end Cyclic.Orders.Flag
end
