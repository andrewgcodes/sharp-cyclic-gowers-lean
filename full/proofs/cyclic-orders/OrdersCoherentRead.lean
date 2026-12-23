import OrdersCoherentScaled

/-! One common comparison list suffices. First apply
the scalar reference identity at the chosen coordinate. Multiply
by the shared row denominator before testing the private boxes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coherent
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}
open Cyclic.Orders.Joint.Batch (Rows Family Bundle project family unpack)
open Cyclic.Orders.Joint.Replicas (pay matchAt three)
open Drop (Trio total move)
variable {K : ℕ} {F : Family n W e f} {R : Rows s W f} (D : Bundle F R m K)


open Replicas (Good selected)

def tag (R : Rows s W f) (hs : s ≤ Wide.tags n) (a : I) (x : H) :=
  Batch.widen hs (R.tag a x)

omit [AddCommGroup H] [Fintype H] in
lemma valid {a : I} {i : Formal H} {hs : s ≤ Wide.tags n}
    (h : i.Valid (tag R hs a)) : i.Valid (R.tag a) :=
  h.mono fun _ _ he => Batch.widen_inj hs he

set_option maxHeartbeats 4200000 in
theorem run (t : Fin v) (hs : s ≤ Wide.tags n)
    (h₀ : l+1 ≤ m) (h₁ : l+1+s+3 ≤ A) (h₂ : s+(l+1+(n+e)+4)+1 ≤ A)
    {z x : Trio I} {w : Fin 9 → I × I} {c : Replicas.Colour n}
    (hz : selected (unpack F R D t) c z) (hw : ∀ a, selected (unpack F R D t) c (move z (w a)))
    (hc : ∀ a, Replicas.key (family F t) (w a) x = Replicas.key (family F t) (w a) z)
    (hx : ∀ a, selected (unpack F R D t) c (move x (w a)))
    (hU : NearFour.Three.Pass A n (three R.P) (Fin.append W D.U) U (fun a => move x (w a)))
    {i j k : Formal H}
    (hi : Good (unpack F R D t) (tag R hs) z w x.1 Prod.fst i)
    (hj : Good (unpack F R D t) (tag R hs) z w x.2.1 Prod.snd j)
    (hk : Good (unpack F R D t) (tag R hs) z w x.2.2 (fun v => -(v.1+v.2)) k)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l)
    (ej : matchAt (unpack F R D t) j i) (ek : matchAt (unpack F R D t) k i) :
    IBox n (Batch.divide R.q U) (pay x i j k (project f t)) := by
  apply Batch.quotient R.pos
  apply hU
  intro a
  obtain ⟨⟨hi₁,hi₂⟩,vi⟩ := hi.2 a
  obtain ⟨⟨hj₁,hj₂⟩,vj⟩ := hj.2 a
  obtain ⟨⟨hk₁,hk₂⟩,vk⟩ := hk.2 a
  have hh := Replicas.compare (unpack F R D t) h₀ hz (hw a) (hc a)
    ⟨hi₁,vi⟩ ⟨hj₁,vj⟩ ⟨hk₁,vk⟩ li lj lk ej ek
  have hy := (hx a).1
  have hv := scaled (R:=R) (x:=move x (w a))
    ⟨D.chosen _ hy.1,D.chosen _ hy.2.1,D.chosen _ hy.2.2⟩ t
    (valid hi₂) (valid hj₂) (valid hk₂) li lj lk
  have hm := Digits.rescale hh R.bound (le_refl _)
  rw [smul_sub] at hm
  exact Replicas.cover hv hm (by omega) h₁ h₂

#print axioms run
end Cyclic.Orders.Joint.Coherent
end
