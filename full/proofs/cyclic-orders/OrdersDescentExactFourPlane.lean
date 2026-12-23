import OrdersDescentExactFourFast
import OrdersDescentExactFourEdge

/-! The hidden coordinates are specified modulo one. Encoding a
compatible triple realizes ordinary characters modulo the lattice.
Both compatibility and the readout are additive on prescribed sums. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Finset
open Nil (integral integral_zero)
open Guard
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {B W : ℝ} (P : Projection γ χ u q B W M)

def chars (γ : Fin m → ZMod p) (y : ZMod p) : Vec m := fun i => center (γ i*y)

lemma chars_congruent (γ : Fin m → ZMod p) (y : ZMod p) :
    Congruent γ y (chars γ y) := fun _ => center_congruent _

lemma chars_bound (γ : Fin m → ZMod p) {y : ZMod p} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : Bohr γ δ y) : ‖chars γ y‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact h i

lemma chars_int {x : Vec m} {y : ZMod p} (h : Congruent γ y x) :
    integral (x - chars γ y) := by
  intro i
  obtain ⟨z,hz⟩ := h i
  obtain ⟨a,ha⟩ := center_congruent (γ i * y)
  exact ⟨z-a,by rw [Pi.sub_apply,chars,Int.cast_sub,← hz,← ha]; ring⟩

lemma chars_affine [NeZero p] (γ : Fin m → ZMod p) : AffineLift (chars γ) := by
  intro x y i
  obtain ⟨a,ha⟩ := AffineLift.clock (γ i*x) (γ i*y)
  obtain ⟨b,hb⟩ := center_congruent (γ i*x)
  obtain ⟨c,hc⟩ := center_congruent (γ i*y)
  obtain ⟨d,hd⟩ := center_congruent (γ i*(x+y))
  rw [mul_add] at hd
  refine ⟨a+b+c-d,?_⟩
  simp only [Pi.sub_apply,Pi.add_apply,chars,mul_add,Int.cast_add,Int.cast_sub]
  linarith

def full (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (x : ZMod p) :=
  (chars γ x,chars χ x)

def seed (x : ZMod p) : Vec (m+u) :=
  pair m u (chars γ x,P.extra (full γ χ x))

lemma seed_affine [NeZero p] : AffineLift (seed P) := by
  intro x y
  unfold seed
  rw [← map_add,← map_sub,pair_int]
  refine ⟨chars_affine γ x y,?_⟩
  simp only [Prod.snd_sub,Prod.snd_add,← map_add,← map_sub]
  exact P.extra_integer _ (chars_affine γ x y) (chars_affine χ x y)

abbrev Bundle (m u q : ℕ) := Raw (m+u) q
abbrev dim (m u q : ℕ) := size (m+u) q

def vis (X : Bundle m u q) : Vec m := ((pair m u).symm X.1).1
def aux (X : Bundle m u q) : Vec u := ((pair m u).symm X.1).2

def read : Bundle m u q →ₗ[ℝ] State m where
  toFun x := (vis x,P.act (x.2.1 - ∑ i, x.2.2 i • P.basis i))
  map_add' x y := by
    simp only [vis,Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,add_smul,sum_add_distrib,
      add_sub_add_comm,Prod.mk_add_mk]
  map_smul' a x := by
    simp only [vis,Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,
      ← Finset.smul_sum,← smul_sub,RingHom.id_apply]
    rfl

def ambient (x : ZMod p) := anchor P.R P.dual (seed P x)

lemma ambient_affine [NeZero p] : AffineLift (ambient P) := by
  intro x y
  unfold ambient
  rw [← map_add,← map_sub]
  exact anchor_int _ _ (seed_affine P x y)

structure Fits (x : ZMod p) (X : Bundle m u q) : Prop where
  first : integral (X.1 - seed P x)
  middle : integral (X.2.1 - P.R X.1)
  last : integral (X.2.2 - P.dual X.2.1)

variable {P} {x y : ZMod p} {X Y : Bundle m u q}

lemma Fits.add [NeZero p] (hx : Fits P x X) (hy : Fits P y Y) : Fits P (x+y) (X+Y) := by
  constructor
  · rw [Prod.fst_add]
    convert iadd (iadd hx.first hy.first) (seed_affine P x y) using 1
    abel
  · simp only [Prod.snd_add,Prod.fst_add,map_add,add_sub_add_comm]
    exact iadd hx.middle hy.middle
  simp only [Prod.snd_add,Prod.fst_add,map_add,add_sub_add_comm]
  exact iadd hx.last hy.last

lemma Fits.encoded (h : Fits P x X) :
    integral (encode P.R P.dual X - ambient P x) := by
  have hh := anchor_int P.R P.dual h.first
  rw [map_sub] at hh
  unfold ambient
  convert iadd (congruent P.R P.dual h.middle h.last) hh using 1
  abel

lemma Fits.blocks (h : Fits P x X) (hω : ‖X.2.1‖ ≤ 4) (hd : ‖X.2.2‖ ≤ 4) :
    Cubic.Blocks (smallActive γ χ W) M (read P X).2 :=
  P.blocks _ _ hω hd (by simpa only [neg_sub] using ineg h.last)

#print axioms Fits.encoded
#print axioms Fits.blocks
end Cyclic.Orders.NearFour.Exact.Fast
end
