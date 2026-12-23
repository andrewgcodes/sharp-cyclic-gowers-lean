import OrdersMetricReadStages

/-! The slopes and the original column are fitted at
the same input scale. The hidden rank is exactly the given
ambient column count and the new cost remains linear in bits. -/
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
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)
open NearFour.PairProof (front back front_append back_append join_lifts)
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}
open ScaledPair (Extension unrow)
variable {v h a c : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G}


theorem read_surface :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ u : ℕ, 2 ≤ u → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {n j e v h m s q r d : ℕ},
      1 ≤ n → n ≤ u → j ≤ u → e ≤ u → v ≤ u → 1 ≤ h → h ≤ u → m ≤ u →
      1 ≤ q → q ≤ 2^u → r+d ≤ 2^u →
    ∀ {π : Vec r →+ G} {g : V →+ G}, Function.Surjective g →
    ∀ {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G},
      Chosen π m E i f₀ → ∀ (X : Extension π v h m E i f₀)
      {Y : ZMod p → Vec s} {B : AxisFamily n Y} {T : ZMod p → Prop} {P : Fin d → G},
      (∀ x, T x → ScaledPair.rows X.S (2*h) x) →
      Surface j e B (fun x => q • unrow X.g x) ⟨r,d,π,P⟩ T →
      Nonempty (OnTriples π g E i f₀ (K*u) d) := by
  obtain ⟨C,A,hC,hA,hs⟩ := stages
  let W := A + 20*(C+1)
  refine ⟨5*W+14,by omega,fun u hu => ?_⟩
  obtain ⟨R,hR⟩ := hs u hu
  refine ⟨R,?_⟩
  intro p _ hp G V _ _ _ n j e v h m s q r d hn hn' hj he hv hh hh' hm hq hq' hd
    π g hg E i f₀ hf X Y B T P ht Z
  have hdim : B.m*(r+d) ≤ 2^(48*u) := by
    have hb := B.size.trans (hn'.trans Nat.lt_two_pow_self.le)
    refine (Nat.mul_le_mul hb hd).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hslope,hcolumn⟩ := hR hp
  obtain ⟨M⟩ := match_chart Z hn hslope hdim (by omega) hg
  have hcol := hcolumn ((Nat.le_add_right r d).trans hd) π g hg hf
  have hk : u ≤ W*u := Nat.le_mul_of_pos_left _ (by unfold W;omega)
  have h₀ : 20*(C+1)*u ≤ W*u := Nat.mul_le_mul_right _ (by unfold W;omega)
  have ha : A*u ≤ W*u := Nat.mul_le_mul_right _ (by unfold W;omega)
  have h₁ : 4*((C*u+2*h)+(j+n)) ≤ 20*(C+1)*u := by
    rw [mul_assoc 20,add_mul C,one_mul];omega
  have h₂ : C*u ≤ W*u := Nat.mul_le_mul_right _ (by unfold W;omega)
  have h₃ : (2:ℕ)^u ≤ 2^(W*u) := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨Q⟩ := recover_pair X M ht (by omega) hcol h₁ hq h₂ (he.trans hk) (hn'.trans hk)
    (hd.trans h₃) ha (hv.trans hk) (hm.trans hk) h₀ (hq'.trans h₃)
  exact Q.mono (by rw [add_mul (5*W) 14,mul_assoc 5 W u];omega)

#print axioms read_surface

end Cyclic.Orders.Joint.MetricWord
end
