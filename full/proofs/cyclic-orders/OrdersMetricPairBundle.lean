import OrdersMetricPairFormula

/-! The visible lists, hidden vector and all residue
polynomials are shared across coordinates. The scale divisor
is preserved in each individual error bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Extension Source)
open Response (Point)
open Response.Refine (Chosen)
variable {J K B D v u : ℕ}
open Response.TripleSlope (companion)
open NearFour.Metric (Close)
open NearFour.Slope (Quad alt4)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {π : Vec r →+ G} {g : V →+ G}
    {i : Fin 3} {f : ZMod p → ZMod p → G} {E E' : Point (ZMod p) → Prop}

section
theorem bundle_all (b A : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {v t : ℕ}, N ≤ t → t ≤ v → v ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {r d m : ℕ}, r*d ≤ 2^(A*v) → m ≤ A*v →
    ∀ (ρ : Vec d →+ G) (M : Fin r → ℕ) (g : V →+ G), Function.Surjective g →
    ∀ (E : Point (ZMod p) → Prop) (f : Fin 3 → ZMod p → ZMod p → Fin r → G),
      eps v ≤ pr E → (∀ i, Chosen (Scale.bundle ρ M) m E i (f i)) →
      ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E z) ∧ eps (C*v) ≤ pr S ∧
        ∀ i, ∃ a ≤ C*v*t, Nonempty (Witness (Scale.flatten (Scale.bundle ρ M) 1)
          (productMap r g) S i (f i) (C*v) a) := by
  obtain ⟨C,N,hC,h⟩ := simultaneous b A univ
  refine ⟨C,N,hC,?_⟩
  intro v t hN ht hv
  obtain ⟨H,hH⟩ := h hN ht hv
  refine ⟨H,?_⟩
  intro p _ hp G V _ _ _ r d m hr hm ρ M g hg E f hE hf
  obtain ⟨S,hs,hS,hh⟩ := hH hp hr hm _ _ (onto r hg) E f hE
    (fun i => chosen_bundle (hf i))
  exact ⟨S,hs,hS,fun i => hh i (mem_univ _)⟩

theorem item {ρ : Vec d →+ G} {M : Fin r → ℕ} {f : ZMod p → ZMod p → Fin r → G}
    (hM : ∀ j, 1 ≤ M j)
    (U : Witness (Scale.flatten (Scale.bundle ρ M) 1) (productMap r g) E i f n l)
    {t : Point (ZMod p)} (ht : E t) :
    let z := companion i t
    let x := U.X z.1
    let y := U.Y z.2
    ∃ w : Vec l, ‖w‖ ≤ 2^n ∧
      (∀ j, ∃ a : ℤ, w j - (residue U.P j).eval x y = a) ∧
      ∀ j, Close ρ ((2:ℝ)^n/M j)
        (U.D • f z.1 z.2 j - g (((main U.P U.W).eval x y + U.W w) j)) := by
  obtain ⟨w,hw,hi,he⟩ := U.expand ht
  exact ⟨w,hw,hi,at_scale hM he⟩

#print axioms bundle_all
#print axioms item
end

end Cyclic.Orders.Joint.MetricWord
end
