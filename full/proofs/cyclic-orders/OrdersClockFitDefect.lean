import OrdersClockCodeScale

/-! Subtract the affine digit readout from the scaled
row. Its additive defects are still covered by a polynomial
number of translates of the same original box. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)



def rest (q : ℕ) (f : ZMod m → ℝ) (P : Vec r) (z : ZMod m → Fin r → ℤ)
    (x : ZMod m) := q • f x - eval P (z x)

omit [NeZero m] in
lemma residue (q : ℕ) (f : ZMod m → ℝ) (P : Vec r) (z : ZMod m → Fin r → ℤ)
    (x y : ZMod m) :
    defect (rest q f P z) (x,y) =
    q • defect f (x,y) - eval P (defect z (x,y)) := by
  have he (u) : eval P u = NearFour.Anchor.read P u := (NearFour.Anchor.read_apply _ _).symm
  simp only [defect,rest,he,map_sub,map_add,smul_add,smul_sub]
  abel

lemma palette {q : ℕ} (hq : q ≤ 2^k) {z : ZMod m → Fin r → ℤ}
    (hz : Regular b z) (hn₀ : 1 ≤ n) (h : Walks.Palette n (boxBalls e W) f) (P : Vec r) :
    Walks.Palette (n+b) (boxBalls (k+(n+e)) W) (rest q f P z) := by
  obtain ⟨T,hT⟩ := h
  let S := Cube.values (defect z)
  have hs : S.card ≤ 2^b := hz
  let L := Idx n × ↥S
  have hn : Fintype.card L ≤ 2^(n+b) := by
    unfold L
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul_left _ hs
  let g (c : L) := q • T c.1 - eval P c.2.val
  let j : L → Idx (n+b) := Fin.castLE hn ∘ Fintype.equivFin _
  have hj : Function.Injective j :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let G := Function.extend j g (fun _ => 0)
  refine ⟨G,?_⟩
  intro a b'
  obtain ⟨i,h₀⟩ := hT a b'
  let t : L := (i,⟨defect z (a,b'),Cube.value_mem _ _⟩)
  refine ⟨j t,?_⟩
  have h₁ : G (j t) = g t := hj.extend_apply _ _ _
  change (boxBalls _ W).near _ (defect (rest q f P z) (a,b') - _)
  rw [residue,h₁]
  change (boxBalls _ W).near _ (_ - (q • T i - eval P (defect z (a,b'))))
  rw [sub_sub_sub_cancel_right,← smul_sub]
  have hh := Walks.from_radius h₀ (Nat.lt_two_pow_self (n:=n)).le
  obtain ⟨v,hv,hv'⟩ := hh
  change (boxBalls _ W).near _ (q • (f a + f b' - f (a+b') - T i))
  rw [hv']
  refine ⟨_,fun i => (Denom.Exact.scale_bound hv hq i).trans ?_,Denom.Exact.ev_scale _ _ _⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

#print axioms palette
end Cyclic.Orders.Joint.Digits
end
