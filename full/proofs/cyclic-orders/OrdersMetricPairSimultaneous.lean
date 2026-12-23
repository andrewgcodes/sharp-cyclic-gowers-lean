import OrdersMetricPairRestrict

/-! Select the three companion formulas successively.
Every earlier formula survives unchanged on the final common
triple domain. The order of the quantifiers makes the prime
threshold independent of the ambient group and its periods. -/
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


theorem simultaneous (b A : ℕ) (I : Finset (Fin 3)) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {v t : ℕ}, N ≤ t → t ≤ v → v ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {r m : ℕ}, r ≤ 2^(A*v) → m ≤ A*v →
    ∀ (π : Vec r →+ G) (g : V →+ G), Function.Surjective g →
    ∀ (E : Point (ZMod p) → Prop) (f : Fin 3 → ZMod p → ZMod p → G),
      eps v ≤ pr E → (∀ i, Chosen π m E i (f i)) →
      ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E z) ∧ eps (C*v) ≤ pr S ∧
        ∀ i ∈ I, ∃ d ≤ C*v*t, Nonempty (Witness π g S i (f i) (C*v) d) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,1,le_rfl,?_⟩
    intro v t _ _ _
    refine ⟨0,?_⟩
    intro p _ _ G V _ _ _ r m _ _ π g _ E f hE _
    exact ⟨E,fun _ h => h,by simpa using hE,fun _ h => (notMem_empty _ h).elim⟩
  | @insert i I _ ih =>
    obtain ⟨C,N,hC,h⟩ := ih
    obtain ⟨B,M,hB,h'⟩ := pair (b+1) A
    refine ⟨B*C,N+M+C,Nat.mul_pos hB hC,?_⟩
    intro v t ht htv hv
    have hc : v ≤ C*v := Nat.le_mul_of_pos_left _ hC
    have hw : C*v ≤ t^(b+1) := by rw [pow_succ'];exact Nat.mul_le_mul (by omega) hv
    obtain ⟨H,hH⟩ := h (by omega) htv hv
    obtain ⟨H',hH'⟩ := h' (by omega) (htv.trans hc) hw
    refine ⟨max H H',?_⟩
    intro p _ hp G V _ _ _ r m hr hm π g hg E f hE hf
    obtain ⟨S,hs,hS,hu⟩ := hH (by omega) hr hm π g hg E f hE hf
    have ha := Nat.mul_le_mul_left A hc
    obtain ⟨d,hd,⟨Q⟩⟩ := hH' (by omega) (hr.trans (Nat.pow_le_pow_right (by decide) ha))
      (hm.trans ha) π g hg S i (f i) hS (narrow (hf i) hs)
    rw [mul_assoc B C]
    refine ⟨Q.S,fun z hz => hs z (Q.sub z hz),Q.pop,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨d,hd,⟨Q.witness⟩⟩
    obtain ⟨k,hk,⟨R⟩⟩ := hu j hj
    have hle := Nat.le_mul_of_pos_left (C*v) hB
    exact ⟨k,hk.trans (Nat.mul_le_mul_right _ hle),R.restrict Q.sub hle⟩

#print axioms simultaneous

end Cyclic.Orders.Joint.MetricWord
end
