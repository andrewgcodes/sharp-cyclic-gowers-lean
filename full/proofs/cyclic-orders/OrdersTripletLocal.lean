import OrdersTripletViewScale

/-! Jointly encode the measurement tag and the two
horizontal tags in each role. The measurement component of every
valid word can be used independently of the role component. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}
open NearFour (TripleTest)
open NearFour.PairProof (Tags)
variable {F : Board n e W f} {R : Private s r f}
    {D : First j g n 0 W R.V F.key (fun _ => True)}
    {T : Second D A C} {x : ZMod p} {h : ZMod p × ZMod p → ZMod p}
    {N : ℕ} (M : SetUp F R T) (P : Role F R T h) (E : Witness F R D x z b)

section
def tagBits (n s b j : ℕ) := (s+n)*Tests.asks j+(s+n)*Tests.asks j+b

def seq (P : Role F R T h) (E : Witness F R D x z b) (hb : tagBits n s b j ≤ N) :
    Tags p N :=
  let I := Idx ((s+n)*Tests.asks j)
  let e : Fintype.card ((I × I) × Idx b) ≤ 2^N := by
    simp only [I,Idx,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hb
  fun a y => Fin.castLE e (Fintype.equivFin _ (P.tag a x z y,E.tag y))

lemma separate {hb : tagBits n s b j ≤ N} {a : ZMod p} {i : Formal (ZMod p)}
    (hi : i.Valid (seq P E hb a)) :
    (E.q • i).Valid (P.tag a x z) ∧ i.Valid E.tag := by
  have hv {u v} (he : seq P E hb a u = seq P E hb a v) :
      P.tag a x z u = P.tag a x z v ∧ E.tag u = E.tag v :=
    by
      have hval := congrArg Fin.val he
      exact Prod.mk.inj ((Fintype.equivFin _).injective (Fin.ext hval))
  exact ⟨(hi.mono (fun _ _ he => (hv he).1)).nsmul _,hi.mono fun _ _ he => (hv he).2⟩

#print axioms separate
end

/-! Use exactly one measured prefix for the local
estimate. The full family of simultaneous comparisons remains
available on the same event when several prefixes are glued. -/
section
def event (M : SetUp F R T) (x z : ZMod p) (a : Trio (ZMod p)) :=
  T.E a ∧ M.active a x z

def measuredRow (f : ZMod p → Grid p) (x z : ZMod p) (q : ℕ) (a : ZMod p) :=
  q • star x z (f a)

set_option maxHeartbeats 4500000 in
theorem local_test (hb : tagBits n s b j ≤ N)
    (hp : eps N ≤ pr (event M x z)) (hg : price s 0 (l+b)+4 ≤ g)
    (hn : n ≤ price s 0 (l+b)) (hA : price s 0 (l+b)+5 ≤ A)
    {U : ZMod p → Vec C} (hU : ∀ t v, IBox n (T.U t) v → IBox n (U t) v) :
    ∃ Q : NearFour.TripleTest N l n C (measuredRow f x z E.q) (Meet.lift E.Z),
      Q.E = event M x z ∧ Q.N = 0 ∧ Q.U = U ∧ Q.tag₁ = seq M.one E hb ∧
      Q.tag₂ = seq M.two E hb ∧ Q.tag₃ = seq M.three E hb := by
  refine ⟨⟨_,hp,seq M.one E hb,seq M.two E hb,seq M.three E hb,0,U,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro a c d he i j' v w hi hj hv wi wj wv _ ei ej ev
  obtain ⟨h₁,h₂⟩ := he
  obtain ⟨hi,hi'⟩ := separate M.one E hi
  obtain ⟨hj,hj'⟩ := separate M.two E hj
  obtain ⟨hv,hv'⟩ := separate M.three E hv
  have hx : l+2+b ≤ price s 0 (l+b)+1 := by unfold price;omega
  have ht := M.pay hg hn hA h₁ (u:=1) (x:=fun _ => x) (z:=z)
    (i:=fun _ => E.q • i) (j':=fun _ => E.q • j') (v:=fun _ => E.q • v) (by simp)
    (fun _ => h₂) (fun _ => hi) (fun _ => hj) (fun _ => hv)
    (fun _ => E.short wi) (fun _ => E.short wj) (fun _ => E.short wv)
    (E.match_two hj' hi' wj wi (ej.trans ei.symm) hx)
    (E.match_two hv' hi' wv wi (ev.trans ei.symm) hx)
  rw [once,once,once] at ht
  rw [show w.eval ((0 : ZMod p → ZMod p → ℝ) (a+c+d)) = 0 by simp [Formal.eval],sub_zero]
  have hq (u : Formal (ZMod p)) (a) :
      u.eval (measuredRow f x z E.q a) = E.q • u.eval (star x z (f a)) :=
    Formal.eval_map u (AddMonoidHom.mk' (fun y : ℝ => E.q • y) (fun y y' => smul_add _ y y')) _
  rw [hq,hq,hq]
  exact hU _ _ ht

#print axioms local_test
end

end Cyclic.Orders.Joint.Triplet
end
