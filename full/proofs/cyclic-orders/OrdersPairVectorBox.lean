import OrdersHeightsSelection
import OrdersReturnTwoRestore

/-! Choose a single representative in each fibre of
the horizontal partition. It works for every output coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.PairVector
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Batch (Family)
open Groups (Good)
open Stencil (boxes)
variable {a s N v : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → Vec v}
    {S : ZMod p → Prop} {o : ZMod p}

section
def Partial (k b : ℕ) (f : ZMod p → ZMod p → Vec v)
    (S : ZMod p → Prop) (o : ZMod p) (V : Vec m) :=
  ∃ (T : ZMod p → Idx k → Vec v) (u : ZMod p → ZMod p → Idx k),
    ∀ x, S x → ∀ y i, IBox b V (((f x y - f o y) - T x (u x y)) i)

theorem partial_return (h : Good k b a f 1 S o V) : Partial k b f S o V := by
  have aux (x) : ∃ (T : Idx k → Vec v) (u : ZMod p → Idx k),
      S x → ∀ y i, IBox b V (((f x y - f o y) - T (u y)) i) := by
    by_cases hx : S x
    · obtain ⟨u,hu⟩ := h.2 x hx
      let r := Function.invFun u
      refine ⟨fun i => f x (r i)-f o (r i),u,fun _ y i => ?_⟩
      simpa only [one_smul,Pi.sub_apply] using
        hu y (r (u y)) (Function.invFun_eq (f:=u) (Set.mem_range_self y)).symm i
    exact ⟨0,fun _ => ⟨0,by positivity⟩,fun hz => False.elim (hx hz)⟩
  choose T u ht using aux
  exact ⟨T,u,ht⟩

#print axioms partial_return
end

/-! Two levels of vector tags form one ordered tag. -/
section
def joined {X Y : Type} (P : X → ZMod p → Vec v) (T : ZMod p → Y → Vec v)
    (i : ZMod p → X) (j : ZMod p → ZMod p → Y) : Row 2 (ZMod p) (Vec v) :=
  fun z => P (i (z 0)) (z 1) + T (z 0) (j (z 0) (z 1))

omit [NeZero p] in
theorem tag {X Y : Type} [Fintype X] [Fintype Y] (P : X → ZMod p → Vec v) (T : ZMod p → Y → Vec v)
    (i : ZMod p → X) (j : ZMod p → ZMod p → Y)
    (hx : Fintype.card X ≤ 2^N) (hy : Fintype.card Y ≤ 2^N) :
    D 2 N (joined P T i j) := by
  let σ : X → Idx N := Fin.castLE hx ∘ Fintype.equivFin X
  let τ : Y → Idx N := Fin.castLE hy ∘ Fintype.equivFin Y
  have hs : Function.Injective σ :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  have ht : Function.Injective τ :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let A := Function.extend σ P 0
  let B := fun x => Function.extend τ (T x) 0
  refine Ordered.D_succ.mpr ⟨fun u z => A u (z 0),?_⟩
  intro x
  refine ⟨σ (i x),Ordered.D_succ.mpr ⟨fun v _ => B x v,?_⟩⟩
  intro y
  refine ⟨τ (j x y),Ordered.D_zero.mpr ?_⟩
  have ha : A (σ (i x)) = P (i x) := hs.extend_apply _ _ _
  have hb : B x (τ (j x y)) = T x (j x y) := ht.extend_apply _ _ _
  change P (i x) y + T x (j x y) - A (σ (i x)) y - B x (τ (j x y)) = 0
  rw [ha,hb];abel

#print axioms tag
end

/-! The word covering and tag maps are selected once.
Projecting to a single coordinate is needed only for the final
scalar identity. -/
section
def term (Q : Family n W e f) (z : ZMod p) (i j : Idx n) (a : ZMod p) :=
  f z a + Q.P i a - Q.P j a

def error (Q : Family n W e f) (T : ZMod p → Idx k → Vec v) (x y z w : ZMod p) (i j : Idx n)
    (a b : Idx k) := Q.value x z i - Q.value w y j + (T y a - T z b)

theorem restore (Q : Family n W e f) (hp : eps a ≤ pr S)
    (h : Partial k b f S o V) (hx : a+1+n+n ≤ N) (hy : n+n+k+k ≤ N) :
    ∃ g : Row 2 (ZMod p) (Vec v), D 2 N g ∧ ∀ (x : Fin 2 → ZMod p) (i : Fin v),
      IBox (max (n+e+1) (b+1)) (Fin.append W V) ((f (x 0) (x 1) - g x) i) := by
  obtain ⟨T,u,hu⟩ := h
  obtain ⟨v,_,_,hv⟩ := Ordered.tag_cover hp
  choose i y z h₁ h₂ he _ using hv
  let X := Idx (a+1) × Idx n × Idx n
  let Y := Idx n × Idx n × Idx k × Idx k
  let j := fun x => (i x,Q.id x (z x),Q.id (v (i x)) (y x))
  let P := fun l : X => term Q (v l.1) l.2.1 l.2.2
  let R := fun x (r : Y) => error Q T x (y x) (z x) (v (i x)) r.1 r.2.1 r.2.2.1 r.2.2.2
  let g := fun x t => (Q.label x (z x) t,Q.label (v (i x)) (y x) t,u (y x) t,u (z x) t)
  have hX : Fintype.card X ≤ 2^N := by
    simp only [X,Idx,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hY : Fintype.card Y ≤ 2^N := by
    simp only [Y,Idx,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_,tag P R j g hX hY,?_⟩
  intro x t
  exact ReturnTwo.calc_at (o:=o) (T:=fun a b => T a b t) (u:=u) (Batch.family Q t) (he (x 0)) (x 1)
    (hu _ (h₁ _) _ t) (hu _ (h₂ _) _ t)

#print axioms restore
end

/-! Pass from the ordered two-variable hypothesis
to the row family with common keys and entrywise errors. -/
section
open Ordered (slice)
open Coefficients (chain)
variable {H : Type} [AddCommGroup H]

def uncurryRow (F : Row 2 H (Vec v)) (x y : H) := F (Fin.cons x (Fin.cons y Fin.elim0))

theorem family {F : Row 2 H (Vec v)} (hf : chain (boxes v e W) 2 n F) :
    Nonempty (Family n W e (uncurryRow F)) := by
  obtain ⟨hrows,P,hP,h⟩ := hf
  choose k hk using h
  have htags (a b : H) : ∃ (f : Idx n → Vec v) (j : H → Idx n), ∀ x i, IBox (n+e) W
      ((uncurryRow F a x + uncurryRow F b x - uncurryRow F (a+b) x -
        P (k a b) (Fin.cons x Fin.elim0) - f (j x)) i) := by
    obtain ⟨g,hg⟩ := hk a b
    choose j hj using hg
    refine ⟨fun i => g i Fin.elim0,j,?_⟩
    intro x i
    exact Walks.from_radius (W:=W) (e:=e) (t:=n) (hj x i) Nat.lt_two_pow_self.le
  choose g j hq using htags
  exact ⟨⟨fun a => Walks.from_chain (F:=slice F a) (hrows a),
    fun i y => P i (Fin.cons y Fin.elim0),fun i => Walks.from_chain (F:=P i) (hP i),
    k,j,g,hq⟩⟩

#print axioms family
end

/-! A complete vector chain on a cyclic group of
bounded size has a single ordered tag. All errors lie in one
scalar progression of rank O(1 + d + v n²) and side 2^O(n). -/
section
omit [NeZero p] in
lemma eta (Q : Row 2 (ZMod p) (Vec v)) (x : Fin 2 → ZMod p) :
    uncurryRow Q (x 0) (x 1) = Q x := by
  unfold uncurryRow
  apply congrArg Q
  funext i
  fin_cases i <;> rfl

theorem box (A : ℕ) (ha : 1 ≤ A) :
    ∃ M H N : ℕ, 1 ≤ M ∧ 1 ≤ H ∧ ∀ {p n v d e : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → 1 ≤ v → v ≤ A*n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
      ∀ {W : Vec d} {F : Row 2 (ZMod p) (Vec v)}, Coefficients.chain (boxes v e W) 2 n F →
        ∃ (g : Row 2 (ZMod p) (Vec v)) (r : ℕ) (Y : Vec r),
          D 2 (M*n) g ∧ r ≤ H*(1+d+v*n^2) ∧
          ∀ x i, IBox (M*n) Y ((F x - g x) i) := by
  obtain ⟨M,H,N,hM,hH,h⟩ := Groups.selection A ha
  refine ⟨M,H,N,hM,hH,?_⟩
  intro p n v d e _ hN hn hv hv' hd he hp W F hF
  obtain ⟨Q⟩ := family hF
  obtain ⟨S,o,a,k,b,m,V,hV,hx,hy,hb,hm⟩ := h hN hn hv hv' hd he hp Q
  obtain ⟨g,hg,hg'⟩ := restore Q hV.1 (partial_return hV) hx hy
  refine ⟨g,d+m,Fin.append W V,hg,hm,?_⟩
  intro x i
  have ht := (hg' x i).mono hb
  rwa [eta] at ht

#print axioms box
end

end Cyclic.Orders.Joint.PairVector
end
