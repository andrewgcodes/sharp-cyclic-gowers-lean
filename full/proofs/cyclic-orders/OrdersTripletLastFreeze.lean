import OrdersTripletJointTransfer

/-! At one retained prefix, cancel the two word
readouts against the same member of the global list. Both
charges enter a single progression after rescaling. -/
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
variable {L J H B N : ℕ}
open NearFour (TripleTest AxisFamily)
open NearFour.PairProof (SplitEvent Tags)
open Rect (Box Samples fixBox)
variable {F : Board n e W f} {G : Prepared j L J H C F} {x : ZMod p}
open NearFour.PairProof (Included Surface leg Slot)
variable {V : ZMod p → Vec G.R} {P : Panel G B V}
open Stencil (mix mix_eval mix_length mix_valid)
variable {U : Vec (combined G.R)} {R : Base P U x} (M : Model R)
open NearFour.Formal (Valid)
open NearFour.Three (box_neg)
variable {y y' : ZMod p}
open NearFour.Slope (alt4)
variable {q : Trio (ZMod p)} {φ : Grid p}
open Cyclic.Orders.Joint.Guide (Named)
open Cyclic.Orders.Joint.Mixed (Leaf)
open Walks (Palette)
open Cyclic.Orders.Joint.Restore (Restored)
open Cyclic.Orders.Joint.Guide (Pay)
variable {Q : Atlas P U} {i o : ZMod p} {E : Vec m}

section
def offset (q : ℕ) (a o z : ZMod p) (T : ZMod p → ZMod p → ℝ)
    (f : ZMod p → Grid p) (y : ZMod p) :=
  point (f a-f o) z y + (q:ℝ)⁻¹*(T y a-T y o)

omit [NeZero p] in
lemma offset_id {q : ℕ} (hq : 1 ≤ q) (a o z : ZMod p) (T : ZMod p → ZMod p → ℝ)
    (f : ZMod p → Grid p) (y : ZMod p) :
    q • offset q a o z T f y = q • point (f a-f o) z y + (T y a-T y o) := by
  have hp : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [offset,smul_add,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

omit [NeZero p] in
lemma cancel {q : ℕ} (hq : 1 ≤ q) {f : ZMod p → Grid p} {T g : ZMod p → ZMod p → ℝ}
    (ha : IBox n W (q • diffInput (f a) x z y y' - (g y a - g y' a)))
    (ho : IBox n W (q • diffInput (f o) x z y y' - (g y o - g y' o)))
    (he : IBox b E (Guide.cross (g-T) y y' a o)) :
    IBox (max (n+1) b) (Batch.divide q (Fin.append W E))
      ((point (f a-f o) x y-offset q a o z T f y) -
        (point (f a-f o) x y'-offset q a o z T f y')) := by
  apply Batch.quotient hq
  rw [smul_sub,smul_sub,smul_sub,offset_id hq,offset_id hq]
  have h := ((ha.sub ho).mono (le_max_left _ b)).append (he.mono (le_max_right (n+1) _))
  convert h using 1
  simp only [Guide.cross,diffInput,star,point,Pi.sub_apply,smul_sub]
  abel

#print axioms offset_id
#print axioms cancel
end

/-! The common horizontal label works against a
single member of the list of prototypes. Dependence of the two
unrestricted terms on other indices is preserved. -/
section
def anchorBits (j L J B n : ℕ) := width j L J B n+nameCost j L J*n

lemma local_change (hn : 2 ≤ n) (ha : active Q x a) :
    Named p (anchorBits j L J B n) (fun y y' =>
      IBox n U ((P.D*P.q) • diffInput (f a) x G.z y y' -
        (readout Q x y a-readout Q x y' a))) := by
  obtain ⟨h,hh⟩ := ha
  let S := (Q x h).1
  have hc : Fintype.card (Idx (width j L J B n) × Idx (nameCost j L J*n)) =
      2^anchorBits j L J B n := by simp only [Idx,Fintype.card_prod,Fintype.card_fin,anchorBits,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  refine ⟨fun y => σ (S.axis.tag y,(S.S.s a).own y),?_⟩
  intro y y' hy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective hy)
  rw [readout_eq Q h]
  exact read_at (Q x h).2 hn hh h₁ h₂

def recoverBits (j L J B n k : ℕ) := anchorBits j L J B n+(anchorBits j L J B n+k)

theorem local_pair (hn : 2 ≤ n) (ha : active Q x a) (ho : active Q x o)
    {T : ZMod p → ZMod p → ℝ} (t : ZMod p → Idx k)
    (ht : ∀ y z, t y = t z → IBox b E (Guide.cross (readout Q x - T) y z a o)) :
    Named p (recoverBits j L J B n k) (fun y z =>
      IBox (max (n+1) b) (Batch.divide (P.D*P.q) (Fin.append U E))
        ((point (f a-f o) x y - offset (P.D*P.q) a o G.z T f y) -
          (point (f a-f o) x z - offset (P.D*P.q) a o G.z T f z))) := by
  have h : Named p k (fun y z => IBox b E (Guide.cross (readout Q x - T) y z a o)) := ⟨t,ht⟩
  obtain ⟨v,hv⟩ := (local_change hn ha).pair ((local_change hn ho).pair h)
  refine ⟨v,?_⟩
  intro y z h
  obtain ⟨h₁,h₂,h₃⟩ := hv y z h
  exact cancel (Nat.mul_pos P.dpos P.qpos) h₁ h₂ h₃

#print axioms local_change
#print axioms local_pair
end

/-! Freeze the prefix prototype and then collide the
suffix label with a single reference. On each retained row all
successful prefixes now use a common horizontal function. -/
section
def residualCost (l k : ℕ) := 2*(2*(l+k+k))

def Short (j b : ℕ) (U : Vec m) (φ : ZMod p → ℝ) :=
  Named p j (fun x y => IBox b U (φ x - φ y))

def Partial (s j b : ℕ) (U : Vec m) (f : ZMod p → Grid p) :=
  ∃ o, eps s ≤ pr (fun a => ∃ c : ZMod p → ℝ,
    eps s ≤ pr (fun x => Short j b U (point (f a - f o) x - c)))

set_option maxHeartbeats 3000000 in
theorem retain (hn : 2 ≤ n) {g : ZMod p → ZMod p → ZMod p → ℝ}
    (hp : eps l ≤ pr (fun z : ZMod p × ZMod p => active Q z.1 z.2 ∧ g z.1 = readout Q z.1))
    (hl : 1 ≤ l) (hg : Restored k k k k E g) :
    Partial (residualCost l k) (recoverBits j L J B n k) (max (n+1) k)
      (Batch.divide (P.D*P.q) (Fin.append U E)) f := by
  obtain ⟨T,hT⟩ := hg
  choose i u v h using hT
  obtain ⟨t,ht⟩ := Return.pigeon _ (fun z => i z.1) hp
  let S (x a) := (active Q x a ∧ g x = readout Q x) ∧ i x = t
  obtain ⟨o,ho⟩ := Return.collide S v ht
  let A (a x) := S x a ∧ S x o ∧ v x a = v x o
  have hA : eps (2*(l+k+k)) ≤ pr (fun z : ZMod p × ZMod p => A z.1 z.2) :=
    ho.trans_eq (Ordered.pr_bij (Equiv.prodComm (ZMod p) (ZMod p)) (fun z => A z.1 z.2))
  refine ⟨o,(Return.many A (by omega) hA).trans (Cube.pr_mono ?_)⟩
  intro a ha
  refine ⟨offset (P.D*P.q) a o G.z (T t) f,ha.trans (Cube.pr_mono ?_)⟩
  rintro x ⟨⟨⟨hx,hg⟩,hi⟩,⟨⟨hx',_⟩,_⟩,hv⟩
  apply local_pair hn hx hx' (T:=T t) (u x)
  intro y z hy
  have h₀ := h x a o hv y z hy
  rwa [hg,hi] at h₀

#print axioms retain
end

end Cyclic.Orders.Joint.Triplet
end
