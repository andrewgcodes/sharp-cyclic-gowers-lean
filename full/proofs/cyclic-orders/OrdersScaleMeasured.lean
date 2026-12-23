import OrdersScaleSlices

/-! Replace the entire row slope by a single affine map on
ordinary lifts, in the scaled metric of the fine directions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)

def AffineAt (v b : ℕ) (p : ℕ) [NeZero p] : Prop :=
  ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
    {r d : ℕ}, r*d ≤ 2^(48*v) →
  ∀ (F : (Fin r → Vec d) →+ G) (cover : V →+ G), Function.Surjective cover →
  ∀ (S : ZMod p → Prop) (f : ZMod p → G) (B : ℝ), 0 < B →
    eps (48*v) ≤ pr (NearQuad F B S f) →
    ∃ (T : ZMod p → Prop) (q l : ℕ) (Z : ZMod p → Vec l) (c : V) (L : Vec l →ₗ[ℝ] V),
      (∀ x, T x → S x) ∧ eps b ≤ pr T ∧ 1 ≤ q ∧ q ≤ 2^b ∧ Lifts b Z ∧
      ∀ x, T x → Close F (B*2^b) (q • f x - cover (c+L (Z x)))

theorem affine_at :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ v ≥ 2, ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → AffineAt v (C*v) p := by
  obtain ⟨C,hC,h⟩ := affine 48 (by decide)
  refine ⟨C,hC,fun v hv => ?_⟩
  obtain ⟨R,hR⟩ := h v hv
  exact ⟨R,fun {_} _ hp => hR hp⟩

set_option maxHeartbeats 1600000 in
theorem measured {b : ℕ} (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^(12*(v+1))+1 ≤ K) (hn : 2^n ≤ K)
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U) (hf : Internal π m P f)
    (hl : Long π L) (hL : 2^(48*(v+1)+m+7) ≤ L)
    (hA : AffineAt (v+1) b p) (hd : r*d ≤ 2^(48*(v+1)))
    (cover : V →+ (Fin r → G)) (hc : Function.Surjective cover) :
    ∃ (T : ZMod p → Prop) (q l : ℕ) (Y : ZMod p → Vec l) (c : V) (W : Vec l →ₗ[ℝ] V),
      eps (b+(v+1)) ≤ pr (fun z => P z ∧ T z.1) ∧
      1 ≤ q ∧ q ≤ 2^(b+36*(v+1)) ∧ Lifts b Y ∧
      ∀ s, T s → Close (bundle π A.weight) (2^(36*(v+1)+m+4+b))
        (q • A.pack (F s) - cover (c+W (Y s))) := by
  obtain ⟨q,hq,hq',he⟩ := sampled A hK hC hr hB hn (by omega) (cutoff hp)
    (fun s t ht s' t' ht' => hs s t ht.1 s' t' ht'.1)
    (F:=F) (U:=U) (f:=f) (fun s t ht => h s t ht.1)
    (fun z t ht => hf z t ⟨ht.1.1,ht.2.1.1,ht.2.2.1.1,ht.2.2.2.1⟩)
    hl hL (rich P (v+1)) (fun _ _ ht => ht.2)
  obtain ⟨T,j,l,Y,c,W,hT,hm,hj,hj',hy,hread⟩ := hA hd _ cover hc _ _ _ (by positivity) he
  refine ⟨T,j*q,l,Y,c,W,recover hT hm,Nat.mul_pos hj hq,
    (Nat.mul_le_mul hj' hq').trans_eq (pow_add _ _ _).symm,hy,?_⟩
  intro s hs'
  rw [mul_smul,pow_add _ (36*(v+1)+m+4)]
  exact hread s hs'

#print axioms measured
end Cyclic.Orders.Joint.Scale
end
