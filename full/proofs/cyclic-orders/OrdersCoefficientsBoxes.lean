import OrdersCoefficientsHeight
import OrdersOrderedAtom
import DenomExactInterop
import ShortBox

/-! Word balls keep the metric radius separate from the dyadic bit
length. Flattening signed substitutions preserves coefficient bounds. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup V] {k r d e b a n t s : ℕ} {B : Balls V}
variable {x y : V} {P : Fin d → V} {U : Fin e → V}

def combined (B : Balls V) (t b : ℕ) (P : Fin d → V) : Balls V where
  near j := Thick B (j*t) ((words b P).near j)
  zero j := ⟨0,(words b P).zero _,by rw [sub_zero]; exact B.zero _⟩
  inv := by
    rintro j x ⟨y,hy,hx⟩
    refine ⟨-y,(words b P).inv hy,?_⟩
    simpa only [neg_sub,neg_sub_neg] using B.inv hx
  mono := by
    intro i j x hij hx
    exact hx.mono (Nat.mul_le_mul_right _ hij) (fun _ => (words b P).mono hij)
  triangle := by
    rintro i j x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    refine ⟨u+v,(words b P).triangle hu hv,?_⟩
    rw [add_mul,add_sub_add_comm]
    exact B.triangle hx hy

lemma to_combined (h : Thick B t (RBox b P) x) : (combined B t b P).near 1 x := by
  obtain ⟨y,hy,hx⟩ := h
  exact ⟨y,near_one hy,by rw [one_mul]; exact hx⟩

lemma from_combined (h : (combined B t b P).near n x) :
    Thick B (n*t) (RBox ((b+1)*n) P) x := by
  obtain ⟨y,hy,hx⟩ := h
  exact ⟨y,near_box hy,hx⟩

lemma thick_add (hx : Thick B t (RBox a P) x) (hy : Thick B s (RBox b P) y) :
    Thick B (t+s) (RBox (a+b+1) P) (x+y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  refine ⟨u+v,hu.add hv,?_⟩
  rw [add_sub_add_comm]
  exact B.triangle hx hy

lemma thick_right (P : Fin d → V) (hy : Thick B t (RBox b U) y) :
    Thick B t (RBox b (Fin.append P U)) y := by
  apply hy.mono le_rfl
  intro z hz
  exact Short.box_embed (Fin.natAddEmb d) (fun i => Fin.append_right P U i) hz

lemma thick_pair (hx : Thick B t (RBox a P) x) (hy : Thick B s (RBox b U) y) :
    Thick B (t+s) (RBox (a+b+1) (Fin.append P U)) (x+y) :=
  thick_add (hx.mono le_rfl (fun _ h => h.left U)) (thick_right P hy)

lemma thick_neg (hx : Thick B t (RBox a P) x) : Thick B t (RBox a P) (-x) := by
  obtain ⟨u,hu,hx⟩ := hx
  refine ⟨-u,hu.neg,?_⟩
  simpa only [neg_sub,neg_sub_neg] using B.inv hx

lemma thick_diff (hx : Thick B t (RBox a P) x) (hy : Thick B s (RBox b P) y) :
    Thick B (t+s) (RBox (a+b+1) P) (x-y) := by
  rw [sub_eq_add_neg]
  exact thick_add hx (thick_neg hy)

lemma signed_subst {U : Fin r → V} {W : Fin r → Fin d → V}
    (hw : ∀ i, IBox 0 (W i) (U i)) (hx : RBox b U x) : RBox b (flatten W) x := by
  obtain ⟨m,c,hm,hb,hc,he⟩ := hx
  unfold IBox at hw
  choose z hz hu using hw
  let a := fun i j => c i * z i j
  have ha (i j) : (a i j).natAbs ≤ 2^b := by
    rw [show a i j = c i * z i j from rfl,Int.natAbs_mul]
    exact (Nat.mul_le_mul (hc i) (hz i j)).trans_eq (by rw [pow_zero,mul_one])
  refine ⟨m,flatten a,hm,hb,fun _ => ha _ _,?_⟩
  rw [he,ev_flatten]
  simp only [ev,hu,a,mul_smul,smul_sum]

lemma singleton_signed (v : V) (hr : 0 < r) : IBox 0 (fun _ : Fin r => v) v := by
  let i : Fin r := ⟨0,hr⟩
  refine ⟨Pi.single i 1,?_,?_⟩
  · intro j
    simp only [Pi.single_apply,pow_zero]
    split <;> decide
  · simp [ev,Pi.single_apply,ite_smul]

lemma alt_signed (f : Word k → V) :
    ∃ W : Fin (2^k) → V, (∀ i, ∃ w, W i = f w) ∧ IBox 0 W (alt f) := by
  let e := (Fintype.equivFinOfCardEq (α := Word k)
    (by rw [Fintype.card_finset,Fintype.card_fin] : Fintype.card (Word k) = 2^k)).symm
  refine ⟨fun i => f (e i),fun i => ⟨e i,rfl⟩,fun i => (-1:ℤ)^(e i).card,?_,?_⟩
  · intro i
    simp
  · exact (e.sum_comp (fun w => ((-1:ℤ)^w.card) • f w)).symm

#print axioms signed_subst
#print axioms alt_signed
end Cyclic.Orders.Coefficients
end
