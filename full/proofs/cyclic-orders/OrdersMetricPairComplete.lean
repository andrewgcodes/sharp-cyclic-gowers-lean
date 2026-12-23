import OrdersMetricPairBounds

/-! With the rank exponent fixed before the dimensions
and the prime cutoff chosen last, the original scaled
companion function has a common separately affine readout
and jointly bounded hidden coordinates on actual triples. -/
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


theorem pair (b A : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {v t : ℕ}, N ≤ t → t ≤ v → v ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {r m : ℕ}, r ≤ 2^(A*v) → m ≤ A*v →
    ∀ (π : Vec r →+ G) (g : V →+ G), Function.Surjective g →
    ∀ (E : Point (ZMod p) → Prop) (i : Fin 3) (f : ZMod p → ZMod p → G),
      eps v ≤ pr E → Chosen π m E i f →
      ∃ d ≤ C*v*t, Nonempty (OnTriples π g E i f (C*v) d) := by
  obtain ⟨J,C,D,K,B,N,hJ,hC,hD,hK,hB,ho⟩ := mixed (b+1) A (by omega)
  obtain ⟨P,hP,hR⟩ := read_surface
  let Z := hiddenRank J C K B
  let L := inputBits (b+1) A J C D B
  have hL : A+2 ≤ L := by unfold L inputBits;omega
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small Z 2)
  refine ⟨P*L+Z+1,N+N'+2*J+2,by omega,?_⟩
  intro v t hN ht hv
  have ht' : 2 ≤ t := by omega
  have hv' : 2 ≤ v := ht'.trans ht
  have hsize : J*(2*v) ≤ t^(b+1) := by
    rw [← mul_assoc,pow_succ']
    exact Nat.mul_le_mul (by omega) hv
  obtain ⟨H₁,h₁⟩ := ho (by omega) ht' ht hsize
  have hu : 2 ≤ L*v := hv'.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨H₂,h₂⟩ := hR _ hu
  refine ⟨max H₁ H₂,?_⟩
  intro p _ hp G V _ _ _ r m hr hm π g hg E i f hE hf
  obtain ⟨X,Y,W,d,U,q,hd,hq,hq',⟨X₀⟩⟩ := h₁ (by omega) hr hm π g hg E i f hE hf
  have hn : 1 ≤ J*(2*v) := Nat.mul_pos hJ (by omega)
  have hd' : d ≤ Z*v*t := price_rank hJ (by omega) (by omega) Y.jle Y.P.rank hd
  have hdim := fit_dim (by omega) ht (hN' v (by omega)) hr hd' hL
  have htag := ScaledPair.tag_price (1+8*(b+1)) Y.jle Y.hle'
  have hdom : (D+ScaledPair.tagCost (1+8*(b+1)) 1 C C+(4+B)+(4+C)+1)*(J*(2*v)) ≤ L*v := by
    unfold L inputBits
    rw [add_mul (A+3),mul_assoc _ 2,mul_assoc _ J]
    exact Nat.le_add_left ..
  have ha := Y.ale
  simp only [add_mul,one_mul] at hdom
  have huv := Nat.mul_le_mul_right v hL
  rw [add_mul] at huv
  have h₀ := h₂ (by omega) (Nat.mul_pos hD hn) (by omega) (by omega) (by omega)
    (by omega) hn (by omega) (hm.trans (Nat.mul_le_mul_right v (by omega : A ≤ L))) hq
    (hq'.trans (Nat.pow_le_pow_right (by decide) (by omega))) hdim hg hf X
    (fun x hx => (Y.P.uses x hx).1) X₀
  refine ⟨d,hd'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))),?_⟩
  obtain ⟨Q⟩ := h₀
  exact Q.mono (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (by omega))

#print axioms pair

end Cyclic.Orders.Joint.MetricWord
end
