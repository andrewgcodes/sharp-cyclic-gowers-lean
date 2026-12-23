import OrdersScaleBound

/-! Produce an affine lift of one row family and contract it
on the original pair graph. Both rows and their integer inputs
are genuine values of the restricted graph. -/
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
variable {b : ℕ}

theorem approximate (hz : Lifts n Z) (hC : enlarge v n ^ 7 ≤ C)
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U) (hf : Internal π m P f)
    (hl : Long π L) (hL : 2^(48*(v+1)+m+7) ≤ L)
    (hA : AffineAt (v+1) b p) (hd : r*d ≤ 2^(48*(v+1)))
    (cover : V →+ G) (hc : Function.Surjective cover) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(b+36*(v+1)) ∧
    ∃ M : Term p r b V, ∃ T : ZMod p × ZMod p → Prop,
      (∀ z, T z → P z) ∧ eps (b+(v+1)) ≤ pr T ∧
      ∀ s t, T (s,t) → Close π (2^overhead v n m b)
        (q • F s (A.fine t) - cover (M.form A.fine s t)) := by
  obtain ⟨hK,hr,hB,hn⟩ := adjust hz v
  let T := A.later hK hC hn hz
  obtain ⟨S,q,l,Y,c,W,hp',hq,hq',hy,hf'⟩ :=
    measured T hK hC hr hB hn hp hs h hf hl hL hA hd _ (onto _ hc)
  let M : Term p r b V := ⟨l,Y,hy,c,W⟩
  refine ⟨q,hq,hq',M,fun z => P z ∧ S z.1,fun _ he => he.1,hp',?_⟩
  intro s t ht
  exact contract T hK hC cover M (hf' _ ht.2) t (contract_bound hz.size _ _ _)

#print axioms approximate
end Cyclic.Orders.Joint.Scale
end
