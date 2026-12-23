import OrdersTripletLocal

/-! Select a common reference prefix before measuring
the horizontal words. Collide the three leading labels and then
keep the prefixes having a large conditional triple event. -/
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
def pairBits (n s j : ℕ) := (s+n)*Tests.asks j

def collision (n s j : ℕ) :=
  2*(2*(Tests.loss j n 0+(pairBits n s j+(pairBits n s j+pairBits n s j))))

theorem collide :
    ∃ z, eps (collision n s j) ≤
      pr (fun x => eps (collision n s j) ≤ pr (event M x z)) := by
  let b := pairBits n s j
  have hc : Fintype.card (Idx b × Idx b × Idx b) = 2^(b+(b+b)) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  let key (a : Trio (ZMod p)) (x) := σ (M.one.start a.1 x,M.two.start a.2.1 x,M.three.start a.2.2 x)
  have hm : eps (Tests.loss j n 0) ≤ pr (fun z : Trio (ZMod p) × ZMod p => T.E z.1) := by
    exact T.pop.trans_eq (Cube.pr_pad T.E (ZMod p)).symm
  obtain ⟨z,hz⟩ := Return.collide (fun a _ => T.E a) key hm
  have h : eps (2*(Tests.loss j n 0+(b+(b+b)))) ≤
      pr (fun u : ZMod p × Trio (ZMod p) => event M u.1 z u.2) := by
    apply (hz.trans (Cube.pr_mono (Q:=fun u => event M u.2 z u.1) ?_)).trans
    · exact (Ordered.pr_bij (Equiv.prodComm (Trio (ZMod p)) (ZMod p))
        (fun u => event M u.1 z u.2)).le
    intro u hu
    obtain ⟨hx,ht⟩ := Prod.mk.inj (σ.injective hu.2.2)
    exact ⟨hu.1,hx,Prod.mk.inj ht⟩
  exact ⟨z,Return.many (fun x => event M x z) (by apply Nat.succ_le_of_lt; unfold Tests.loss Tests.density; positivity) h⟩

#print axioms collide
end

/-! The label that enforces the prefix conditions
and the role labels of the measured words have linear bit costs
independent of the requested accuracy. -/
section
def nameCost (j L J : ℕ) :=
  1+4*((2*j+3)*(3*(1+j)+2)+3*j+3*((L+1)*Tests.asks j))+
    2*((L+1)*Tests.asks j)+J

lemma budget (hn : 2 ≤ n) (j L J : ℕ) :
    1 ≤ nameCost j L J ∧ collision n (L*n) j ≤ nameCost j L J*n ∧
    tagBits n (L*n) (J*n) j ≤ nameCost j L J*n ∧ J ≤ nameCost j L J := by
  have h₀ : 1+n*j ≤ (1+j)*n := by rw [add_mul,one_mul,mul_comm j];omega
  have h₁ : (2*j+3)*(3*(1+n*j)+2*n) ≤ (2*j+3)*(3*(1+j)+2)*n := by
    conv_rhs => rw [mul_assoc (2*j+3),add_mul (3*(1+j)),mul_assoc 3]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 3 h₀) le_rfl)
  have h₂ : pairBits n (L*n) j = ((L+1)*Tests.asks j)*n := by unfold pairBits;ring
  have h₃ : Tests.loss j n 0 ≤ ((2*j+3)*(3*(1+j)+2)+3*j)*n := by
    unfold Tests.loss Tests.density
    rw [zero_mul,add_zero,zero_add,add_mul ((2*j+3)*_),show (n+(n+n))*j=3*j*n by ring]
    exact Nat.add_le_add h₁ le_rfl
  unfold collision
  rw [h₂]
  have hc : tagBits n (L*n) (J*n) j = (2*((L+1)*Tests.asks j)+J)*n := by unfold tagBits;ring
  rw [hc]
  unfold nameCost
  refine ⟨by omega,?_,Nat.mul_le_mul_right _ (by omega),by omega⟩
  conv_rhs => rw [add_mul,add_mul _ (2*((L+1)*Tests.asks j)),add_mul 1,one_mul,mul_assoc 4,
    add_mul ((2*j+3)*_+_),mul_assoc 3 ((L+1)*Tests.asks j) n]
  omega

#print axioms budget
end

end Cyclic.Orders.Joint.Triplet
end
