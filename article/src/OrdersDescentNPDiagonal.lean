import OrdersDescentNPCandidates
import OrdersDescentNPUses

/-! Diagonal reading in reverse recovery. Choose one integer row per
retained function, so the alphabet of residual functions does not grow.
The rows on the diagonal are realized by integer lifts of zero circles.
Only the residual multipliers are frozen into separate readouts. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Denom.Exact Coefficients
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {d b e j L M r : ℕ}

theorem NP.diagonal_IBox (hb : 1 ≤ b) {Q : Fin d → ℝ} {f : H → ℝ}
    {A : H → Prop} (hf : ∀ x, A x → IBox b Q (f x)) :
    ∃ g : H → ℝ, NP 1 (d*b) g ∧ ∀ x, A x → g x = f x := by
  have rows (x : H) : ∃ a : Fin d → ℤ, (∀ i, (a i).natAbs ≤ 2^b) ∧
      (A x → ev Q a = f x) := by
    by_cases hx : A x
    · obtain ⟨a,ha,he⟩ := hf x hx
      exact ⟨a,ha,fun _ => he.symm⟩
    · exact ⟨0,by simp,fun h => (hx h).elim⟩
  choose a ha he using rows
  exact ⟨_, NP.diagonal_scalar hb Q a ha, he⟩

theorem npBalls_diagonal (hb : 1 ≤ b) {P : Fin d → H → ℝ} (hP : ∀ i, NP j M (P i))
    {S : Finset (H → ℝ)} (hS : ∀ f ∈ S, Thick (npBalls H e L) r (IBox b P) f)
    (T : H → H → ℝ) :
    ∃ g : H → ℝ, NP (j+1) (d*(M+b)) g ∧
      ∃ R : Finset (H → ℝ), R.card ≤ S.card * 2^((L+2)*r) ∧
        (∀ u ∈ R, NP e (r*L) u) ∧ ∀ x, T x ∈ S → ∃ u ∈ R, T x x = g x + u x := by
  have rows (f : H → ℝ) : ∃ a : Fin d → ℤ, (∀ i, (a i).natAbs ≤ 2^b) ∧
      (f ∈ S → (npBalls H e L).near r (f - ev P a)) := by
    by_cases h : f ∈ S
    · obtain ⟨y,⟨a,ha,rfl⟩,hr⟩ := hS f h
      exact ⟨a,ha,fun _ => hr⟩
    · exact ⟨0,by simp,fun h' => (h h').elim⟩
  choose a ha hr using rows
  let err := fun f => f - ev P (a f)
  have herr (f) (hf : f ∈ S.image err) : (npBalls H e L).near r f := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact hr v hv
  obtain ⟨R,hR,hu,he⟩ := npBalls_candidates herr
  refine ⟨_, NP.diagonal hb hP (fun x => a (T x)) (fun x => ha _), R,
    hR.trans (Nat.mul_le_mul_right _ card_image_le),hu,?_⟩
  intro x hx
  obtain ⟨u,hum,hux⟩ := he (err (T x)) (mem_image_of_mem _ hx) x
  refine ⟨u,hum,?_⟩
  change T x x - ev P (a (T x)) x = u x at hux
  exact sub_eq_iff_eq_add'.mp hux

/-- A common bit ceiling gives fixed powers for all the new lists. -/
theorem npBalls_diagonal_pow (hL : 2 ≤ L) (hd : d ≤ L) (hr : r ≤ L)
    {P : Fin d → H → ℝ} (hP : ∀ i, NP j L (P i))
    {S : Finset (H → ℝ)} (hc : S.card ≤ 2^L)
    (hS : ∀ f ∈ S, Thick (npBalls H e L) r (IBox L P) f)
    (T : H → H → ℝ) :
    ∃ g : H → ℝ, NP (j+1) (L^3) g ∧
      ∃ R : Finset (H → ℝ), R.card ≤ 2^(L^4) ∧
        (∀ u ∈ R, NP e (L^2) u) ∧ ∀ x, T x ∈ S → ∃ u ∈ R, T x x = g x + u x := by
  obtain ⟨g,hg,R,hR,hu,he⟩ := npBalls_diagonal (by omega : 1 ≤ L) hP hS T
  refine ⟨g,hg.mono ?_,R,hR.trans ?_,fun u h => (hu u h).mono ?_,he⟩
  · rw [show 3 = 2+1 from rfl,pow_succ' L 2]
    exact Nat.mul_le_mul hd (by nlinarith only [Nat.mul_le_mul_right L hL])
  · refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hh : 4 ≤ L^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hL _)
    nlinarith only [Nat.mul_le_mul_left (L+2) hr,Nat.mul_le_mul_right (L^2) hh,
      Nat.mul_le_mul_right L hL]
  · rw [sq]
    exact Nat.mul_le_mul_right _ hr

#print axioms NP.diagonal_IBox
#print axioms npBalls_diagonal
#print axioms npBalls_diagonal_pow
end Cyclic.Orders.Agreement
end
