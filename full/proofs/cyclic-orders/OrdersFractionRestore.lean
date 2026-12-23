import OrdersFractionOpposite

/-! Apply the vector theorem to a restriction of
the supported pairs, then restore triples paying only the
completion threshold in addition to the pair loss. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
open Reclose (Retraction)
open Tall (labelExp wordExp entropyExp)
variable {S} [Tall.Scale] {i : Fin 3} {E : Point (ZMod p) → Prop} {A B t : ℕ}
    {W : Submodule ℝ (Vec r)} {P : Opposite p r} {J : Retraction W}


set_option maxHeartbeats 1600000 in
theorem fraction_slot (A : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, A ≤ B ∧ ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], N ≤ p →
    ∀ {r : ℕ} {D : Point (ZMod p) → Prop} {P : Opposite p r}
      {W : Submodule ℝ (Vec r)} (J : Retraction W) (i : Fin 3),
    eps (A*t^labelExp) ≤ pr D → P.Valid (A*t^labelExp) D i → r ≤ A*t^wordExp →
    Separate (fun z => shadow D i z.1 z.2) (P.remainder J) →
    ∃ E, (∀ z, E z → D z) ∧ eps (B*t^labelExp) ≤ pr E ∧ P.Fractional J B t E i := by
  obtain ⟨K,hK,h⟩ := Fraction.compress (A+1) (by omega)
  let B := K+(A+1)
  refine ⟨B,by unfold B;omega,fun t ht => ?_⟩
  obtain ⟨N,hN⟩ := h t ht
  refine ⟨N,?_⟩
  intro p _ hp r D P W J i hd hv hr hs
  have h₁ : A*t^labelExp+1 ≤ (A+1)*t^labelExp := by
    have := Nat.one_le_pow labelExp t (by omega)
    rw [add_mul,one_mul]
    omega
  have hh : A*t^labelExp ≤ (A+1)*t^labelExp := by omega
  have hv' := hv.mono hh (fun z h => h : ∀ z, D z → D z)
  have hr' := hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ A))
  let L := (LinearMap.id : Vec r →ₗ[ℝ] Vec r) - J.P
  have hcut := lift_pairs (m:=K*t^labelExp) i hd
    (fun T => Nonempty (Fraction.Certificate K t T P.X P.Y (P.remainder J)))
    (fun _ _ he => Fraction.hereditary he le_rfl)
    (fun T hT hρ => hN hp T P.X P.Y P.Q (fun x y => P.H (x,y)) L
      ((eps_le h₁).trans hρ) (Fraction.restrict_pair hs hT) hv'.1 hv'.2.1 hr'
      (remainder_integral J)
      (fun x y u => hv'.entry_bound (hT _ u)) (fun x y u => hv'.integral (hT _ u)))
  obtain ⟨E,hE,he,hP⟩ := hcut
  have hf : P.Fractional J K t E i := hP
  refine ⟨E,hE,(eps_le ?_).trans he,hf.mono (Nat.le_add_right _ _) (fun _ h => h)⟩
  unfold B
  rw [add_mul K]
  exact Nat.add_le_add_left h₁ _

#print axioms fraction_slot

end Cyclic.Orders.Joint.Response
end
