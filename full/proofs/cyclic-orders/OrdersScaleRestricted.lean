import OrdersScaleZero

/-! Trim the rows on which a chosen coarse reference has too
few common completions. Freeze the multiplier on pairs, so
the retained rows still have the required total mass. -/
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

theorem zero_order (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^(2*v+1)+1 ≤ K) (hn : 2^n ≤ K) (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) A.coarse (Function.swap f))
    (hl : Long π L) (hL : 2^(4*(2*v+1)+m+6) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(3*(2*v+1)) ∧
    ∃ ref : Coeff r → ZMod p, ∃ T : ZMod p × ZMod p → Prop,
      (∀ z, T z → P z) ∧ eps (4*(2*v+1)) ≤ pr T ∧ ∀ s t, T (s,t) →
        Close (bundle π A.weight) (2^(3*(2*v+1)+m+3))
          (q • (A.pack (F s)-A.pack (F (ref (A.coarse s))))) := by
  obtain ⟨ref,he,hp'⟩ := Plane.common A.coarse hp
  let S := fun z : ZMod p × ZMod p => Plane.Both P A.coarse ref z.1 z.2
  let b := 2*v+1
  let g := fun z : ZMod p × ZMod p => A.pack (F z.1) - A.pack (F (ref (A.coarse z.1)))
  have hh : eps b ≤ pr (fun z => P z ∧
      Admissible (bundle π A.weight) (2^(3*b)) (2^(3*b+m+3)) (g z)) := by
    apply (cutoff (P:=S) hp').trans
    refine Cube.pr_mono (fun z hz => ⟨hz.1.1,?_⟩)
    exact zero_test A hK hC hr hB hn hs h h₀ hl hL (he z.1).symm hz.2
  obtain ⟨q,hq,hq',ha⟩ := Cells.single (Nat.one_le_pow _ _ (by decide)) P g hh
  let T := fun z => P z ∧ Close (bundle π A.weight) (2^(3*b+m+3)) (q • g z)
  refine ⟨q,hq,hq',ref,T,fun z hz => hz.1,?_,fun _ _ hz => hz.2⟩
  rw [Nat.cast_pow,Nat.cast_ofNat] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(3*b))
  apply le_trans _ ha
  change (2:ℝ)^(3*b)*eps (4*b) ≤ eps b
  rw [eps,eps,show 4*b=3*b+b by omega,pow_add]
  exact le_of_eq (by field_simp)

#print axioms zero_order
end Cyclic.Orders.Joint.Scale
end
