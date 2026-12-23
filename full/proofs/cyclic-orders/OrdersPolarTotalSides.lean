import OrdersPolarWordSides

/-! Sum the discrepancies in the original integer
group before any expansion of the words into digits. The
result applies to both kinds of retained integers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3)
    {h : X p 3} {w : Word 3} {i k : Fin 3}
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)
variable (z : ZMod p → ZMod p → ℤ)
variable {N : ℕ}


theorem mixed_side (hh : G.T h)
    (hz : ∀ x y, shadow G.D s x y → (z x y).natAbs ≤ N)
    (he : i ≠ k) :
    (∑ j, mixedWord G s z h i k j).natAbs ≤ 432*N := by
  have hb (j) : |mixedWord G s z h i k j| ≤ 12*(N:ℤ) := by
    have h₀ := discrepancy_side G s z hh hz j
    have h₁ := kappa_side G s z hh hz j he
    rw [mixedWord,Int.abs_eq_natAbs]
    omega
  have ht := (abs_sum_le_sum_abs (fun j => mixedWord G s z h i k j) univ).trans
    (sum_le_sum (s:=univ) (fun j _ => hb j))
  rw [sum_const,card_univ,show Fintype.card (Fin (copiesDiag 3)) = 36 from Fintype.card_fin _,
    nsmul_eq_mul,Int.abs_eq_natAbs] at ht
  omega

theorem w_mixed_side (hh : G.T h) (he : i ≠ k) (a : Fin (G.H s).C.q) :
    (∑ j, mixedWord G s (fun x y => (G.H s).C.w x y a) h i k j).natAbs ≤
      432*(G.H s).C.W a :=
  mixed_side G s _ hh (fun x y hx => (G.H s).C.floors x y hx a) he

theorem z_mixed_side (hh : G.T h) (he : i ≠ k) (a : Fin (G.H s).C.k) :
    (∑ j, mixedWord G s (fun x y => (G.H s).C.z x y a) h i k j).natAbs ≤
      432*2^(B*t^Tall.wordExp) :=
  mixed_side G s _ hh (fun x y hx => (G.H s).C.side x y hx a) he

#print axioms mixed_side
#print axioms w_mixed_side
#print axioms z_mixed_side

end Cyclic.Orders.Joint.Polarize
end
