import OrdersTensorPrice

/-! Reclosure with all parameters explicit.
The exact identity and the single new congruence use the
unchanged coarse table, and all surviving projected pair
functions are separately Freiman on the actual projections. -/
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
open Reclose (Tube Retraction Wide killed enlarged insertTop)
variable {S} [Fact (Nat.Prime p)] {N b m B t : ℕ}
    {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
    {ω : Fin m → Vec (S.q+S.width)}


set_option maxHeartbeats 3200000 in
theorem reclosure (k A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {S : Sheet p} {D : Point (ZMod p) → Prop}
      {F : Point (ZMod p) → ℝ} {n r q a u : ℕ},
      S.Prepared D F n r q a → Separate3 D F → eps n ≤ pr D →
      fullLength n r q ≤ A*t^k → A*t^k ≤ 2^u →
      2^(bitsFor n u+3) ≤ p → 2^((n+r+2)^5) < p →
      ∃ E, (∀ x, E x → D x) ∧ eps (8*(n+1)+7) ≤ pr E ∧
      ∃ γ U m, S.q+S.width+m ≤ fullLength n r q ∧
      ∃ ω : Fin m → Vec (S.q+S.width), S.Projected γ U (n+2) E ∧
        ∃ J : ∀ i, Retraction (S.kernelAt γ U (n+2) i),
          S.Reclosed ω (S.kernelAt γ U (n+2)) J E F (2^finalBits n u C t) := by
  obtain ⟨C,hC,hc⟩ := reclose_sheet k A hA
  refine ⟨C,hC,?_⟩
  intro t ht p _ S D F n r q a u hS hf hd hw hu hp hl
  have h₀ : S.width ≤ 2^u := by
    apply hS.bounded.width_le.trans
    apply le_trans _ (hw.trans hu)
    unfold fullLength
    omega
  obtain ⟨γ,hγ,U,m,hm,ω,hT,E,hE,he,hP⟩ := hS.gather hf hd h₀ hp hl
  have hlen : S.q+S.width+m ≤ fullLength n r q :=
    Nat.add_le_add (Nat.add_le_add hS.bounded.topRank hS.bounded.width_le) hm
  let J := fun i => Classical.choice (Reclose.retract (S.kernelAt γ U (n+2) i))
  have hz := hc t ht (hS.restrict hE) hγ hT (hlen.trans hw) J
  refine ⟨E,hE,he,γ,U,m,hlen,ω,hP,J,?_⟩
  intro x hx
  obtain ⟨v,hv,heq,hi⟩ := hz x hx
  exact ⟨v,hv.trans (final_height S (hlen.trans (hw.trans hu))),heq,hi⟩

#print axioms reclosure

end Cyclic.Orders.Joint.Response
end
