import OrdersControlTwistBCH

/-!
# The pure-slice rank bridge

All base translates have the same twisting matrix, phase and trivial
lattice scalar. Its integral rank bounds the loss in rational dimension
needed to force the commutators into the central character kernel.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Frame
open Sharp (Z)
open Sharp.Vertical Module Slice
set_option autoImplicit false
variable {d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)}
  (A : Frame G N r) (χ : Z r) (u : Columns G U m)

theorem twist_explicit (hU : G.CommInto U U N) (F : G.Readout)
    (hne : ∃ z, A.mode F χ z ≠ 0) :
    ∃ M : Sharp.Twist.IMat m,
      (∀ i j, (M i j:ℝ) = A.sliceForm χ u (axis i 1) (axis j 1)) ∧
      (∀ q : Vec d, Sharp.Twist.Conditions M (A.slicePhase χ u) (fun _ => 1)
        (fun t => A.mode F χ (G.project (G.mul q (G.exp (extendQ u.φ t)))))) ∧
      ∃ U' ≤ U, finrank ℚ (VecQ d ⧸ U') ≤ finrank ℚ (VecQ d ⧸ U) + M.rank ∧
        G.CommInto U' U (A.ker χ) := by
  have he := A.sliceForm_comm χ u hU
  obtain ⟨M,hM⟩ := A.integer_matrix χ u hU _ he F hne
  exact ⟨M,hM,A.slice_conditions χ u hU hM F,Slice.cut u M,cut_le u M,
    cut_codim u M,A.cut_comm χ u hU _ he hM⟩

theorem twist_of_commInto (hU : G.CommInto U U N) (F : G.Readout)
    (hne : ∃ z, A.mode F χ z ≠ 0) :
    ∃ (M : Sharp.Twist.IMat m) (B : Vec m → Vec m → ℝ) (θ : Z m → ℂ),
      (∀ q : Vec d, Sharp.Twist.Conditions M B θ
        (fun t => A.mode F χ (G.project (G.mul q (G.exp (extendQ u.φ t)))))) ∧
      ∃ U' ≤ U, finrank ℚ (VecQ d ⧸ U') ≤ finrank ℚ (VecQ d ⧸ U) + M.rank ∧
        G.CommInto U' U (A.ker χ) := by
  obtain ⟨M,_,hc,hr⟩ := A.twist_explicit χ u hU F hne
  exact ⟨M,A.slicePhase χ u,fun _ => 1,hc,hr⟩

theorem twist (hU : ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N)
    (F : G.Readout) (hne : ∃ z, A.mode F χ z ≠ 0) :
    ∃ (M : Sharp.Twist.IMat m) (B : Vec m → Vec m → ℝ) (θ : Z m → ℂ),
      (∀ q : Vec d, Sharp.Twist.Conditions M B θ
        (fun t => A.mode F χ (G.project (G.mul q (G.exp (extendQ u.φ t)))))) ∧
      ∃ U' ≤ U, finrank ℚ (VecQ d ⧸ U') ≤ finrank ℚ (VecQ d ⧸ U) + M.rank ∧
        G.CommInto U' U (A.ker χ) :=
  A.twist_of_commInto χ u (fun x y hx _ => hU x y hx) F hne

#print axioms twist_explicit
#print axioms twist_of_commInto
#print axioms twist
end Cyclic.Orders.Nil.Frame
