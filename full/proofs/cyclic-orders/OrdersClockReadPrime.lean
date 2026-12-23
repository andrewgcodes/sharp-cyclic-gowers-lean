import OrdersClockReadBlock

/-! A representation on a full translate of the
small cyclic block, with one fixed shift after projecting back.
The prime may be chosen after the small modulus and all input data. -/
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



def Reads (n r : ℕ) (W : Vec d) (f : ZMod m → ℝ) :=
  ∃ (p : ℕ) (_ : NeZero p), m ≤ p ∧ ∃ (y : ZMod p) (a : ZMod m) (S : ZMod m → Prop),
    eps (r+1) ≤ pr S ∧
    ∃ (q l : ℕ) (Z : ZMod p → Vec l) (c : Y d) (L : Vec l →ₗ[ℝ] Y d),
      1 ≤ q ∧ q ≤ 2^r ∧ Lifts r Z ∧
      ∀ x, S x → Close (step W ⊥) (2^(n+r))
        (q • real W ⊥ (f (x+a)) - project W ⊥ (c + L (Z (block y x))))

theorem reads :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {m n d e : ℕ} [NeZero m], 2 ≤ n → d ≤ 2^(48*n) →
    ∀ {W : Vec d} {f : ZMod m → ℝ}, Walks.Palette n (boxBalls e W) f →
      Reads (n+1+e) (C*n) W f := by
  obtain ⟨C,hC,h⟩ := Scale.affine_at
  refine ⟨C,hC,?_⟩
  intro m n d e _ hn hd W f hf
  obtain ⟨R,hR⟩ := h n hn
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max m R)
  let _ : Fact (Nat.Prime p) := ⟨hq⟩
  obtain ⟨hm,hr⟩ := max_le_iff.mp hp
  obtain ⟨T,q,l,Z,c,L,_,ht,h₀,h₁,hZ,hL⟩ := hR hr
    (show 1*d ≤ 2^(48*n) by simpa using hd) (unitMap W) (project W ⊥)
    (QuotientAddGroup.mk'_surjective _) _ _ (2^(n+1+e)) (by positivity) (near hn hf p)
  obtain ⟨y,a,S,hμ,hS⟩ := choose_block m hm ht
  refine ⟨p,inferInstance,hm,y,a,S,hμ,q,l,Z,c,L,h₀,h₁,hZ,?_⟩
  intro x hx
  have hh := (one W).mp (hL _ (hS _ hx).1)
  rw [pow_add (2:ℝ) (n+1+e) (C*n)]
  rw [← (hS x hx).2]
  exact hh

#print axioms reads
end Cyclic.Orders.Joint.Digits
end
