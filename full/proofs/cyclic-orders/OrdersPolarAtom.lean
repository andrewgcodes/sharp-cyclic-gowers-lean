import OrdersPolarTransfer

/-! The squared Fourier mass at a heavy atom
of a real derivative gives an explicit fourth-mass lower
bound on the same atom. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open Response (Point toSteps)
variable {n : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p 3 → Prop} {ξ : X p 3 → ZMod p} {D : Point (ZMod p) → Prop}


omit [NeZero p] in
lemma real_der (f : ZMod p → ℝ) (h : X p r) :
    der (fun x => (f x:ℂ)) h = (fun x => (faceFn f h x:ℂ)) := by
  funext x
  simp [der,corner,faceFn,twist]

lemma mass_atom {h : X p r} {a : ZMod p} (hm : eps n ≤ freqMass f h a) :
    eps (n*2) ≤ ‖hat (der (fun x => (f x:ℂ)) h) a‖^4 := by
  rw [eps_pow,real_der,show (4:ℕ) = 2*2 from rfl,pow_mul]
  exact pow_le_pow_left₀ (eps_pos _).le hm _

lemma single_amount (g : ZMod p → ℂ) (P : ZMod p → Prop) {a : ZMod p} (ha : P a) :
    ‖hat g a‖^4 ≤ amount g P := by
  unfold amount
  have hs : ∀ x ∈ (univ : Finset (ZMod p)), 0 ≤ (if P x then ‖hat g x‖^4 else 0) := by
    intro x _
    split <;> positivity
  simpa only [if_pos ha] using single_le_sum hs (mem_univ a)

#print axioms real_der
#print axioms mass_atom
#print axioms single_amount

end Cyclic.Orders.Joint.Polarize
end
