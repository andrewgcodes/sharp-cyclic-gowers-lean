import OrdersScaleOutput

/-! Run the first and second lift in order. After the first
restriction, the uniform lower bound on the completion mass is
used on the opposite axis of the actual surviving domain. -/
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
open NearFour (Separate)
open Plane (represents)
variable {a b c e w h z : ℕ} {Y : ZMod p → Coeff r →+ G} {W : ZMod p → Coeff r → G}

def remaining (v b : ℕ) := b+(v+1)
def den (v b : ℕ) := b+36*(v+1)
def finalDen (v : ℕ) := 3*(2*v+1)

structure Budget (p r d n C m v w a e b c h z : ℕ) [NeZero p] (L : ℝ) : Prop where
  enough : 2 ≤ 2^w
  original : (2^w)^7 ≤ C
  first : enlarge v n ^ 7 ≤ C
  second : enlarge (remaining v b) n ^ 7 ≤ C
  last : enlarge (remaining (remaining v b) c) n ^ 7 ≤ C
  rank : r*d ≤ 2^(48*(v+1))
  affine1 : AffineAt (v+1) b p
  affine2 : AffineAt (remaining v b+1) c p
  gap1 : 2^(48*(v+1)+m+7) ≤ L
  gap2 : 2^(48*(remaining v b+1)+secondCost n m w a e+7) ≤ L
  gap3 : 2^(4*(2*remaining (remaining v b) c+1)+secondCost n m w a e+6) ≤ L
  total : finalDen (remaining (remaining v b) c)+den v b+den (remaining v b) c+a ≤ h
  error : let i := den v b
          let j := den (remaining v b) c
          let k := finalDen (remaining (remaining v b) c)
          let o := secondCost n m w a e
          max (k+j+a+overhead v n m b) (max (k+i+overhead (remaining v b) n o c)
            (i+j+(residualCost (remaining (remaining v b) c) n o+1)))+2 ≤ z

set_option maxHeartbeats 2400000 in
theorem assembly (T : Data n (2^w) C Z) (cover : V →+ G) (hc : Function.Surjective cover)
    (hb : Budget p r d n C m v w a e b c h z L)
    (hz : Lifts n Z) (hp : eps v ≤ pr P) (hn : Nice Z n P) (hf : Separate P f)
    (hl : Long π L)
    (hr : represents π m T.fine T.coarse P f F Y U W)
    {q : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 2^a) {M : Coeff r →+ (Fin r → G)} {g : Coeff r → Fin r → G}
    (he : ∀ s t, P (s,t) → Close (bundle π T.weight) (2^e)
      (q • T.pack (F s) - (M (T.fine s) + g (T.coarse s)))) :
    Nonempty (Decomposition π cover T.fine T.coarse P f
      (4*(4*(2*remaining (remaining v b) c+1))) b c h z) := by
  have hrow : Row π m P f T.fine T.coarse F U := fun s t he => (hr s t he).1
  obtain ⟨u,hu,hu',M₁,E₁,h₁,hp₁,hw⟩ := approximate T hz hb.first hp hn.row hrow
    (exact_internal hf.2) hl hb.gap1 hb.affine1 hb.rank cover hc
  obtain ⟨hc',Y',W',hcol⟩ := middle T hz hb.enough hb.original hr hq' he
  have hr₁ : ∀ z, swapSet E₁ z → swapSet P z := fun _ he => h₁ _ he
  have hd : r*d ≤ 2^(48*(remaining v b+1)) :=
    hb.rank.trans (Nat.pow_le_pow_right (by decide) (by unfold remaining;omega))
  have hp' := hp₁.trans_eq (swap_mass E₁).symm
  obtain ⟨t,ht,ht',s,hs,hs',M₂,j,E₂,h₂,hp₂,hr₂⟩ :=
    tail T hz hb.second hb.last hp'
      (fun _ _ he _ _ he' => hn.col _ _ (hr₁ _ he) _ _ (hr₁ _ he'))
      (hcol.weaken le_rfl hr₁)
      ((subtracted (F:=F) (π:=π) (m:=secondCost n m w a e) T hn hf q).weaken le_rfl hr₁)
      (hc'.weaken le_rfl h₁) hl hb.gap2 hb.gap3 hb.affine2 hd cover hc
  have ht₂ : ∀ z, swapSet E₂ z → E₁ z := fun z hz => h₂ (z.2,z.1) hz
  exact finish T.fine T.coarse cover M₁ M₂ s t q u j
    (fun s t => F s (T.fine t)) (fun s t => Y' t (T.fine s)) hs ht hq hu hs' ht' hq' hu'
    hb.total hb.error (fun z h => h₁ z (ht₂ z h)) (hp₂.trans_eq (swap_mass E₂).symm)
    (fun s t h => hw s t (ht₂ _ h)) (fun s t h => (hr₂ t s h).1)
    (fun s t h => (hr₂ t s h).2)

#print axioms assembly
end Cyclic.Orders.Joint.Scale
end
