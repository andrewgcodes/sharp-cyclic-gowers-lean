import OrdersReturnNearFourGlue
import OrdersRectFreeze

/-! One partner rectangle with a frozen offset and partner. Its two
opposite tests have the same shifted total, so their reference term
cancels with no restriction on the length of its coefficient list. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)
abbrev Tags (p j : ℕ) := ZMod p → ZMod p → Tag j
abbrev Joint (j : ℕ) := Tag j × Tag j × Tag j × Tag j × Tag j
def other (P Q R : Tags p j) (b c a' b' : ZMod p) (x : ZMod p) : Joint j :=
  (P a' x,Q b x,R c x,Q b' x,R (b+c-b') x)

def leg (F N : ZMod p → ZMod p → ℝ) (P Q R : Tags p j) (v b' a : ZMod p) :
    Slot p j where
  own := P a
  other x := (Q b' x,R (v-a-b') x)
  F := F a
  J := F b' + F (v-a-b') - N v

variable [NeZero p] {Y : ZMod p → Vec r} {B : AxisFamily n Y}
  {F N : ZMod p → ZMod p → ℝ} {U : ZMod p → Vec d}
  {P Q R : Tags p j} {E : Rect.Tri (ZMod p) → Prop}

def LawAt (n e : ℕ) (F N : ZMod p → ZMod p → ℝ) (U : ZMod p → Vec d)
    (Y : ZMod p → Vec r) (P Q R : Tags p j) (E : Rect.Tri (ZMod p) → Prop) :=
  ∀ a b c, E (a,b,c) → ∀ i j k w : W p, i.Valid (P a) → j.Valid (Q b) → k.Valid (R c) →
    i.length ≤ 2^(4*n) → j.length ≤ 2^(4*n) → k.length ≤ 2^(4*n) → w.length ≤ 2^(4*n) →
    i.eval Y = w.eval Y → j.eval Y = w.eval Y → k.eval Y = w.eval Y →
    IBox e (U (a+b+c)) (i.eval (F a) + j.eval (F b) + k.eval (F c) - w.eval (N (a+b+c)))

lemma lawAt (h : TripleTest j l e d F Y) (hl : 4*n ≤ l) :
    LawAt n e F h.N h.U Y h.tag₁ h.tag₂ h.tag₃ h.E := by
  intro a b c he i j k w hi hj hk wi wj wk ww
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  exact h.test _ _ _ he _ _ _ _ hi hj hk (wi.trans hpow) (wj.trans hpow) (wk.trans hpow)
    (ww.trans hpow)

lemma LawAt.next (h : LawAt n e F N U Y P Q R E) :
    LawAt n e F N U Y Q R P (E ∘ Rect.rot.symm) := by
  intro a b c he i j k w hi hj hk wi wj wk ww ei ej ek
  have hh := h c a b he k i j w hk hi hj wk wi wj ww ek ei ej
  rwa [show c+a+b = a+b+c by abel,
    show k.eval (F c)+i.eval (F a)+j.eval (F b) = i.eval (F a)+j.eval (F b)+k.eval (F c)
      by abel] at hh

def Included (e : ℕ) (A : Vec d) (U : Vec r) :=
  ∀ x, IBox e A x → IBox e U x

lemma LawAt.side (h : LawAt n e F N U Y P Q R E)
    {a b c v t b' : ZMod p} {V : Vec s} (hv : a+b+c=v)
    (hc : Rect.corners E (a,b,c) (a+t,b'))
    (h₀ : Included e (U v) V) (h₁ : Included e (U (v+t)) V)
    (hs : ∀ i k, k ≤ B.M i →
      WordSplit n Y (P a) (other P Q R b c (a+t) b') (k • B.v i))
    {t' u : Slot p j} (ht : t'.own = Q b) (ht' : t'.F = F b)
    (hu : u.own = R c) (hu' : u.F = F c) :
    Side e B V (leg F N P Q R v b' a) t' u (N v) := by
  obtain ⟨_,hc₀,hc₁,hc₂⟩ := hc
  have h2 : v-a-b' = b+c-b' := by rw [← hv]; abel
  have h3 : a+b'+(b+c-b') = v := by rw [← hv]; abel
  have h4 : a+t+b+c = v+t := by rw [← hv]; abel
  have h5 : a+t+b'+(b+c-b') = v+t := by rw [← hv]; abel
  constructor
  · intro x y hx hy lx ly hxy
    change y.Valid (fun z => (Q b' z,R (v-a-b') z)) at hy
    rw [h2] at hy
    have hh := h a b' (b+c-b') hc₀ x y y y hx
      (hy.mono fun _ _ he => (Prod.mk.inj he).1)
      (hy.mono fun _ _ he => (Prod.mk.inj he).2) lx ly ly ly hxy rfl rfl
    rw [h3] at hh
    apply h₀
    simp only [leg,h2,Formal.eval_sub_fun,Formal.eval_add_fun]
    convert hh using 1
    abel
  intro i k hk
  obtain ⟨x,y,hx,hy,lx,ly,he⟩ := hs i k hk
  have hy₁ : y.Valid (P (a+t)) := hy.mono (fun _ _ e => congrArg Prod.fst e)
  have hy₂ : y.Valid (Q b) := hy.mono (fun _ _ e => congrArg (fun v => v.2.1) e)
  have hy₃ : y.Valid (R c) := hy.mono (fun _ _ e => congrArg (fun v => v.2.2.1) e)
  have hy₄ : y.Valid (Q b') := hy.mono (fun _ _ e => congrArg (fun v => v.2.2.2.1) e)
  have hy₅ : y.Valid (R (b+c-b')) := hy.mono (fun _ _ e => congrArg (fun v => v.2.2.2.2) e)
  refine ⟨x,y,hx,?_,ht.symm ▸ hy₂,hu.symm ▸ hy₃,lx,ly,he,?_⟩
  · change y.Valid (fun z => (Q b' z,R (v-a-b') z))
    rw [h2]
    exact fun v w hw => Prod.ext (hy₄ v w hw) (hy₅ v w hw)
  have lw := ly.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 4*n))
  have h₃ := h (a+t) b c hc₁ y y y y hy₁ hy₂ hy₃ lw lw lw lw rfl rfl rfl
  have h₄ := h (a+t) b' (b+c-b') hc₂ y y y y hy₁ hy₄ hy₅ lw lw lw lw rfl rfl rfl
  rw [h4] at h₃
  rw [h5] at h₄
  simp only [ht',hu',leg,h2,Formal.eval_sub_fun,Formal.eval_add_fun]
  convert Three.box_sub (h₁ _ h₃) (h₁ _ h₄) using 1
  abel

#print axioms LawAt.side
end PairProof
end Cyclic.Orders.NearFour
end
