import OrdersWeylGridFlagStep

/-! Promotion on every subset of the step coordinates, with one retained
set chosen before the first radius or accuracy. Induction on the set of
coordinates permits each pair of earlier tests to use different witnesses.
No simultaneous choice over displacements costs any density. -/
noncomputable section
namespace Cyclic.Orders.Flag.Grid
open Finset Function
open Sharp (eps)
open NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false


/-- Prune only by the sizes of fibres. The surviving set works
for every tolerance and every first radius with a pointwise input. -/
theorem uniform {r n b : ℕ} {p m d : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {s : X p r} {T : Tensor r m} {E : X p r → Prop} {S S' : ℝ}
    (hn : 2 ≤ n) (hz : Lifts n Z) (hs : StableGrid n Z) (hc : ∀ x, Congruent γ x (Z x))
    (he : eps n ≤ Cube.pr E) (hS : S' ≤ S) (hS' : S' ≤ eps (2*(12*(n+r+2))+1)) :
    ∃ F, (∀ h, F h → E h) ∧ eps (n+1) ≤ Cube.pr F ∧
      ∀ R ζ : ℝ, 0 ≤ ζ →
      (∀ h, E h → ∀ i l x, smallActive γ χ R l → smallActive γ χ S x →
        DenomGrid.Near (2^b) ζ (skew T i l x (fun j => edge Z (s j) (h j)))) →
      ∀ h, F h → ∀ i l x (z : Fin r → Vec m),
        smallActive γ χ R l → smallActive γ χ S' x →
        (∀ j, z j = edge Z (s j) (h j) ∨ smallActive γ χ S' (z j)) →
        DenomGrid.Near (2^((12*(n+r+2)+b)*2^r)) (2^r * ζ) (skew T i l x z) := by
  let Input (R ζ : ℝ) := ∀ h, E h → ∀ i l x, smallActive γ χ R l → smallActive γ χ S x →
    DenomGrid.Near (2^b) ζ (skew T i l x (fun j => edge Z (s j) (h j)))
  let P (A : Word r) (h : X p r) := ∀ R ζ : ℝ, 0 ≤ ζ → Input R ζ →
    Tests γ χ Z s T n b R S' ζ A h
  have hbase (h) (hh : E h) : P ∅ h := by
    intro R ζ _ hin i l x z hl hx ha
    have hz' : z = fun j => edge Z (s j) (h j) := by
      funext j
      exact (ha j).resolve_right (fun h' => notMem_empty _ h'.1)
    rw [hz',Cost,card_empty,bits,pow_zero,one_mul]
    exact hin h hh i l x hl (HallProof.small_mono hx hS)
  have step (A : Word r) (j) (hj : j ∉ A) (h) (hh : P A h)
      (hp : eps (n+r+2) ≤ mass (P A) j h) : P (insert j A) h := by
    intro R ζ hζ hin
    apply insert_axis hn hz hs hc hζ hS' hj (hh R ζ hζ hin)
    exact hp.trans (Cube.pr_mono fun _ h' => h' R ζ hζ hin)
  obtain ⟨F,hF,hden,hP⟩ := iterate P he hbase step
  refine ⟨F,hF,hden,?_⟩
  intro R ζ hζ hin h hh i l x z hl hx ha
  have h' := hP h hh R ζ hζ hin i l x z hl hx
    (fun j => (ha j).imp_right fun hj => ⟨mem_univ j,hj⟩)
  rw [Cost,card_univ,Fintype.card_fin] at h'
  exact HallProof.RatAt.mono h' (bits_upper _ _ _) le_rfl

/-- Fixed-parameter consumer interface for denominator unification. -/
theorem promote {r n b : ℕ} {p m d : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {s : X p r} {T : Tensor r m} {E : X p r → Prop} {R S S' ζ : ℝ}
    (hn : 2 ≤ n) (hz : Lifts n Z) (hs : StableGrid n Z) (hc : ∀ x, Congruent γ x (Z x))
    (he : eps n ≤ Cube.pr E) (hζ : 0 ≤ ζ) (hS : S' ≤ S) (hS' : S' ≤ eps (2*(12*(n+r+2))+1))
    (h : ∀ h, E h → ∀ i l x, smallActive γ χ R l → smallActive γ χ S x →
      DenomGrid.Near (2^b) ζ (skew T i l x (fun j => edge Z (s j) (h j)))) :
    ∃ F, (∀ h, F h → E h) ∧ eps (n+1) ≤ Cube.pr F ∧ ∀ h, F h → ∀ i l x (z : Fin r → Vec m),
      smallActive γ χ R l → smallActive γ χ S' x →
      (∀ j, z j = edge Z (s j) (h j) ∨ smallActive γ χ S' (z j)) →
      DenomGrid.Near (2^((12*(n+r+2)+b)*2^r)) (2^r * ζ) (skew T i l x z) := by
  obtain ⟨F,hF,hden,hp⟩ := uniform (b:=b) (T:=T) (s:=s) (χ:=χ) hn hz hs hc he hS hS'
  exact ⟨F,hF,hden,hp R ζ hζ h⟩

#check uniform
#check promote
#print axioms uniform
#print axioms promote
end Cyclic.Orders.Flag.Grid
end
