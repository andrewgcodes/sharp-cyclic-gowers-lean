import OrdersMetricWordPrice

/-! Recover the mixed unary identities from the actual
chosen pair on the original triple domain. The input chart
and the axis chart are both retained for reconstruction. -/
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
open ScaledPair (Selection Second Source SecondBound Working)
open Response (Point)
open Response.Refine (Chosen)
variable {J K D O q a c B v h h' : ℕ}


def spanLength (D J v : ℕ) := 4*(D*(J*(2*v)))

theorem mixed (b A : ℕ) (hb : 1 ≤ b) :
    ∃ J C D K B N : ℕ, 1 ≤ J ∧ 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ K ∧ 1 ≤ B ∧
    ∀ {v t : ℕ}, N ≤ v → 2 ≤ t → t ≤ v → J*(2*v) ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m : ℕ}, r ≤ 2^(A*v) → m ≤ A*v →
    ∀ (π : Vec r →+ G) (cover : Z →+ G), Function.Surjective cover →
    ∀ (E : Point (ZMod p) → Prop) (i : Fin 3) (f : ZMod p → ZMod p → G),
      eps v ≤ pr E → Chosen π m E i f →
      ∃ (X : ScaledPair.Extension π (2*v) (J*(2*v)) m E i f)
        (Y : Source π cover (ScaledPair.unrow X.g) X.S (J*(2*v)) m (J*(2*v))
          (spanLength D J v+1) C K t)
        (W : AxisFamily (D*(J*(2*v))) Y.P.Y)
        (d : ℕ) (U : Fin d → G) (q : ℕ),
        d ≤ 4*(B*(1+Y.P.u+ScaledPair.sixRank Y.j*t)) ∧
        1 ≤ q ∧ q ≤ 2^(4*(J*(2*v))+Y.a) ∧
        Nonempty (Surface (ScaledPair.tagCost (1+8*b) (J*(2*v)) Y.j Y.h')
          (4*(J*(2*v))+B*(J*(2*v))) W (fun x => q • ScaledPair.unrow X.g x)
          ⟨r,d,π,U⟩ Y.P.T) := by
  obtain ⟨J,C,hJ,hC,h⟩ := ScaledPair.both b A hb
  obtain ⟨D,hD,hg⟩ := axes_price b C hC
  obtain ⟨K,B,N,hK,hB,htest⟩ := h (4*D*J*2)
  refine ⟨J,C,D,K,B,N,hJ,hC,hD,hK,hB,?_⟩
  intro v t hv ht ht' hnt
  obtain ⟨H,hH⟩ := htest hv ht ht' hnt
  refine ⟨H,?_⟩
  intro p _ hp G Z _ _ _ r m hr hm π cover hc E i f hE hf
  have hl : spanLength D J v ≤ 4*D*J*2*v := le_of_eq (by unfold spanLength;ring)
  obtain ⟨X,Y,⟨T⟩⟩ := hH hp hr hm hl π cover hc E i f hE hf
  have hn : 2 ≤ J*(2*v) := (show 2 ≤ 2*v by omega).trans (Nat.le_mul_of_pos_left _ hJ)
  obtain ⟨W,hW⟩ := hg _ hn Y T
  obtain ⟨d,U,q,hd,hq,hq',hs⟩ := surface T W (Nat.mul_pos hD (by omega)) le_rfl hW
  exact ⟨X,Y,W,d,U,q,hd,hq,hq',hs⟩

#print axioms mixed

end Cyclic.Orders.Joint.MetricWord
end
