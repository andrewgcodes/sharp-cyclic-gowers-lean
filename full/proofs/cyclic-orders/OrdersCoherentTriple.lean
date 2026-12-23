import OrdersCoherentRead

/-! The tags, surviving triples, and generators for a
total are fixed simultaneously across all coordinates. -/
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


structure Triple (l J : ℕ) where
  E : Trio I → Prop
  pop : eps (700*n) ≤ pr E
  inside : ∀ x, E x → D.T x.1 ∧ D.T x.2.1 ∧ D.T x.2.2
  one : I → H → Idx (Replicas.tagBits n)
  two : I → H → Idx (Replicas.tagBits n)
  three : I → H → Idx (Replicas.tagBits n)
  rank : I → ℕ
  size : ∀ t, rank t ≤ J
  U : ∀ t, Vec (rank t)
  check : ∀ x, E x → ∀ a, ∀ i j k : Formal H, i.Valid (one x.1) → j.Valid (two x.2.1) →
    k.Valid (three x.2.2) → i.length ≤ 2^l → j.length ≤ 2^l → k.length ≤ 2^l →
    matchAt (unpack F R D a) j i → matchAt (unpack F R D a) k i →
    IBox n (U (total x)) (pay x i j k (project f a))

open Replicas (selected)

set_option maxHeartbeats 5800000 in
theorem build (a₀ : Fin v) (hs : s ≤ Wide.tags n) (hn : 1 ≤ n)
    (h₀ : l+1 ≤ m) (h₁ : l+1+s+3 ≤ A) (h₂ : s+(l+1+(n+e)+4)+1 ≤ A)
    {J : ℕ} (hf : NearFour.Three.Family 9 A n (s*v+s*v+s*v) (d+D.r) J) :
    Nonempty (Triple D l J) := by
  let D₀ := unpack F R D a₀
  obtain ⟨c,hc⟩ := Replicas.choose D₀
  obtain ⟨j,U,u,E,hj,hE,ht⟩ := NearFour.Three.freeze_shifts (by decide) hf
    (show 1 ≤ 3*(1+n*9)+2*n by omega) (selected D₀ c) hc (three R.P) (Fin.append W D.U)
  obtain ⟨z,hz,hg⟩ := Replicas.fix_keys (family F a₀) hE u
  obtain ⟨a,ha⟩ := Replicas.make_tag D₀ hn (tag R hs) z u Prod.fst
  obtain ⟨b,hb⟩ := Replicas.make_tag D₀ hn (tag R hs) z u Prod.snd
  obtain ⟨g,hg'⟩ := Replicas.make_tag D₀ hn (tag R hs) z u (fun y => -(y.1+y.2))
  obtain ⟨hz',hs',_⟩ := ht z hz
  have hμ := (Drop.emono (show (2*9+3)*(3*(1+n*9)+2*n)+(n+(n+n))*9 ≤ 700*n by omega)).trans hg
  refine ⟨⟨_,hμ,fun x hx => (ht x hx.1).1.1,a,b,g,j,hj,fun y => Batch.divide R.q (U y),?_⟩⟩
  intro x hx t i j' k hi hj' hk li lj lk ej ek
  exact run D t hs h₀ h₁ h₂ (z:=z) (w:=u) (c:=c) hz' hs' hx.2
    (ht x hx.1).2.1 (ht x hx.1).2.2 (ha _ i hi) (hb _ j' hj') (hg' _ k hk) li lj lk ej ek

#print axioms build
end Cyclic.Orders.Joint.Coherent
end
