import OrdersControlProbe
import OrdersControlBudget
import OrdersPartnersTransfer

/-!
# Marginal tails and the actual chord law

For the second endpoint reverse the chord and index its list by the
negative displacement. This uses the very same ambient pair-uniformity
hypothesis as the first endpoint.
-/
noncomputable section
namespace Cyclic.Orders.Geometric
open Module
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Nonempty Ω] [Fintype H] [AddCommGroup H]
  {n C₀ L R₀ R : ℕ} {ν : Law Ω} {X Y : Ω → H} {A T η δ : ℝ}

theorem transfer_list (hA : 0 < A) (hn : 2 ≤ n) (hl : L ≤ 2^(C₀*n)) (hr : R₀ ≤ C₀*n^C₀)
    (hu : (Law.unif Ω).map (fun ω => (X ω, Y ω-X ω)) = Law.unif (H × H))
    (Z : H → WhiteSpace R)
    (hz : ∀ v, ‖v‖ = 1 → ν.probability (fun ω => T < |⟪v,Z (X ω)⟫|) ≤
      Real.exp (-((A + 3*C₀)*n)))
    (W : H → Fin L → Submodule ℝ (WhiteSpace R))
    (hw : ∀ u t, finrank ℝ (W u t) ≤ R₀+1) :
    ν.probability (fun ω => missed (W (Y ω-X ω)) T (Z (X ω))) ≤
      (ν.KL (Law.unif Ω)+1)/(A*n) := by
  have hn' : 0 < n := by omega
  apply transfer hu (fun u x => missed (W u) T (Z x)) (show 0 < A*n by positivity)
  intro u
  have h := missed_tail ν (fun ω => Z (X ω)) (Real.exp_pos _).le hz (hw u)
  rw [Nat.cast_add,Nat.cast_one] at h
  exact h.trans (exp_cost A hn hl hr)

/-- A difference that is large but avoids the two exceptional events
has all its coordinates small in its own listed space. -/
theorem chord_witness (hA : 0 < A) (hn : 2 ≤ n) (hl : L ≤ 2^(C₀*n))
    (hr : R₀ ≤ C₀*n^C₀) (hη : 0 < η) (hkl : (ν.KL (Law.unif Ω)+1)/(A*n) ≤ η/4)
    (hxy : (Law.unif Ω).map (fun ω => (X ω,Y ω-X ω)) = Law.unif (H × H))
    (hyx : (Law.unif Ω).map (fun ω => (Y ω,X ω-Y ω)) = Law.unif (H × H))
    (f g : H → WhiteSpace R)
    (hf : ∀ v, ‖v‖ = 1 → ν.probability (fun ω => T < |⟪v,f (X ω)⟫|) ≤
      Real.exp (-((A + 3*C₀)*n)))
    (hg : ∀ v, ‖v‖ = 1 → ν.probability (fun ω => T < |⟪v,g (Y ω)⟫|) ≤
      Real.exp (-((A + 3*C₀)*n)))
    (hp : η ≤ ν.probability (fun ω => δ*R/2 ≤ ‖g (Y ω)-f (X ω)‖^2))
    (W : H → Fin L → Submodule ℝ (WhiteSpace R))
    (hw : ∀ u t, finrank ℝ (W u t) ≤ R₀+1)
    (hm : ∀ ω, 0 < ν.mass ω → ∃ t, g (Y ω)-f (X ω) ∈ W (Y ω-X ω) t) :
    δ*R/2 ≤ ((R₀:ℝ)+1)*(2*T)^2 := by
  have h₁ := (transfer_list hA hn hl hr hxy f hf W hw).trans hkl
  have h₂ := (transfer_list hA hn hl hr hyx g hg (fun u => W (-u)) (fun u => hw (-u))).trans hkl
  simp only [neg_sub] at h₂
  have h₃ := (add_le_add h₁ h₂).trans_lt ((show η/4 + η/4 < η by linarith).trans_le hp)
  obtain ⟨ω,hω,he,hf',hg'⟩ := find_outside ν h₃
  have hb := missed_norm (hw (Y ω-X ω)) (hm ω hω) hf' hg'
  rw [Nat.cast_add,Nat.cast_one] at hb
  exact he.trans hb

#print axioms transfer_list
#print axioms chord_witness
end Cyclic.Orders.Geometric
