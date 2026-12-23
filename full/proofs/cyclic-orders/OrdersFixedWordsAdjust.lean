import OrdersFixedWordsSecond

/-! An entry is a defect equation or a private bound.
An observation assigns one number to each row and to each fixed
prototype. It can be obtained by evaluating a signed word or by
taking a difference between two suffixes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tests
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr pr_mono)
open Ordered (Idx)
open NearFour (Vec)
open NearFour.Three (Pass Family box_add box_sub box_neg)
open Drop (Trio total move)
open Replicas (three)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [AddCommGroup I] [Fintype I]
    {l n k d r e A m j s C b : ℕ} {W : Vec d} {U : Vec r}

section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

abbrev Ask (I : Type) := I ⊕ (I × I)
abbrev Value (I : Type) (n : ℕ) := (I ⊕ Idx n) → ℝ

def single (x : I) : Ask I := Sum.inl x
def edge (x y : I) : Ask I := Sum.inr (x,y)

def row (v : Value I n) (a : I) := v (Sum.inl a)
def proto (v : Value I n) (a : Idx n) := v (Sum.inr a)

def delta (key : I → I → Idx n) (v : Value I n) (a b : I) :=
  row v a + row v b - row v (a+b) - proto v (key a b)

def TrueAt (key : I → I → Idx n) (P : I → Vec r) (W : Vec d)
    (l : ℕ) (v : Value I n) : Ask I → Prop
  | .inl a => Wide.Pair (P a) W l l (row v a)
  | .inr (a,b) => IBox l W (delta key v a b)

def Match (l : ℕ) (v : Value I n) :=
  ∀ i, IBox l W (row v (D.a i)) ∧ IBox l W (proto v (D.c i))

def initial (x : I) (h : Ask I → Prop) :=
  ∀ i, h (edge x (other D.a x i)) ∧ h (single (other D.a x i))

lemma pair_sub {x y : ℝ} (hx : Wide.Pair U W l l x) (hy : Wide.Pair U W l l y) :
    Wide.Pair U W (l+1) (l+1) (x-y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  obtain ⟨u',v',hu',hv',rfl⟩ := hy
  exact ⟨_,_,hu.sub hu',hv.sub hv',by abel⟩

omit [Fintype I] in
lemma minus {a : Ask I} {v w : Value I n}
    (hv : TrueAt key P W l v a) (hw : TrueAt key P W l w a) :
    TrueAt key P W (l+1) (v-w) a := by
  rcases a with x|⟨x,y⟩
  · exact pair_sub hv hw
  change IBox l W (delta key v x y) at hv
  change IBox l W (delta key w x y) at hw
  change IBox (l+1) W (delta key (v-w) x y)
  convert hv.sub hw using 1
  unfold delta row proto
  simp only [Pi.sub_apply]
  abel

#print axioms pair_sub
#print axioms minus
end

/-! Acceptance on the fixed stack sends one row into
the common progression. Subtract two observations to compare
measurements made at a common reference. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

theorem evaluate {x : I} {v : Value I n} (hx : D.T x)
    (h : initial D x (TrueAt key P W l v)) (hh : Match D l v)
    (hk : l+3 ≤ k) :
    IBox m D.U (row v x) := by
  apply D.test x hx
  intro i
  let y := other D.a x i
  have he : x+y = D.a i := by change x + (D.a i-x) = _;abel
  have hc : key x y = D.c i := congrFun (D.same x hx) i
  have h₁ : IBox l W (delta key v x y) := (h i).1
  have h₂ : Wide.Pair (P y) W l l (row v y) := (h i).2
  obtain ⟨a,b,ha,hb,hv⟩ := h₂
  unfold delta at h₁
  rw [he,hc,← hv] at h₁
  have h₃ := box_sub (box_add (h₁.mono (Nat.le_succ _)) (box_add (hh i).1 (hh i).2))
    (hb.mono (by omega : l ≤ l+2))
  refine ⟨-a,_,(box_neg ha).mono (by omega),h₃.mono hk,?_⟩
  abel

lemma difference {x : I} {v w : Value I n} (hx : D.T x)
    (hv : initial D x (TrueAt key P W l v)) (hw : initial D x (TrueAt key P W l w))
    (hh : Match D (l+1) (v-w)) (hk : l+4 ≤ k) :
    IBox m D.U (row v x - row w x) := by
  exact evaluate D hx (fun i => ⟨minus (hv i).1 (hw i).1,minus (hv i).2 (hw i).2⟩) hh hk

#print axioms evaluate
#print axioms difference
end

/-! Change a live row to its shifted copy using just
one reference pair. Separate the original error list from the
first comparison list. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def change (v : Value I n) (a h : I) := row v a - row v (a+h)

def reference (a t : I) (h : Ask I → Prop) :=
  initial D a h ∧ initial D (a+t) h ∧ h (edge a t)

lemma adjust {a b t : I} {v w : Value I n}
    (hk : l+4 ≤ k) (hm : m ≤ l)
    (hb : D.T b) (ht : D.T (b+t)) (he : key a t = key b t)
    (hv : reference D b t (TrueAt key P W l v))
    (hw : reference D b t (TrueAt key P W l w))
    (hh : Match D (l+1) (v-w)) (ha : IBox l W (delta key v a t)) :
    IBox (l+1) (Fin.append W D.U) (change v a t - change w b t) := by
  have h₁ := difference D hb hv.1 hw.1 hh hk
  have h₂ := difference D ht hv.2.1 hw.2.1 hh hk
  have h₃ : IBox l W (delta key v b t) := hv.2.2
  unfold delta at ha h₃
  rw [he] at ha
  have h := (ha.sub h₃).append ((h₁.sub h₂).mono (Nat.succ_le_succ hm))
  unfold change
  convert h using 1
  abel

#print axioms adjust
end

end Cyclic.Orders.Joint.Tests
end
