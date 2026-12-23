import OrdersRadixReturnTriples

/-! Select a measured pair on a dense restriction of the
original triples. The calibration can be chosen in advance.
The selected measurements persist on every later restriction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}


def Acquired [NeZero p] [NeZero P] (K n : ℕ) (E : Point (ZMod p) → Prop)
    (i : Fin 3) (β : Low p → ZMod P) : Prop :=
  ∃ (t : Low p) (L R : Low p → Prop) (W : Low p → ZMod P → ℂ) (A : Low p → ℂ),
    Measured K n L (fun z => β (z+t)) R W A ∧
    ∀ x, E x → R (pairAt i x-t)

lemma Acquired.restrict [NeZero p] [NeZero P] {β : Low p → ZMod P}
    (h : Acquired K n D i β) (he : ∀ x, E x → D x) : Acquired K n E i β := by
  obtain ⟨t,L,R,W,A,hM,hh⟩ := h
  exact ⟨t,L,R,W,A,hM,fun x hx => hh x (he _ hx)⟩

def Prepared [NeZero p] [NeZero P] (a K n : ℕ) (D : Point (ZMod p) → Prop)
    (i : Fin 3) (β : Low p → ZMod P) : Prop :=
  ∀ E : Point (ZMod p) → Prop, (∀ x, E x → D x) → eps (a*n) ≤ pr E →
    ∃ S : Point (ZMod p) → Prop, (∀ x, S x → E x) ∧ eps ((K+a+1)*n) ≤ pr S ∧
      Acquired K n S i β

theorem prepare_from_pairs [NeZero p] [NeZero P] {β : Low p → ZMod P}
    (hn : 2 ≤ n)
    (h : ∀ S : Low p → Prop, (∀ z, S z → projected D i z) → eps ((a+1)*n) ≤ pr S →
      ∃ t R W A, Measured K n (portion S t) (fun z => β (z+t)) R W A ∧
        eps (K*n+1) ≤ pr (restore t R) ∧ ∀ z, restore t R z → S z) :
    Prepared a K n D i β := by
  intro E he hm
  have hs := dense_mass i hm
  obtain ⟨t,R,W,A,hM,hR,hS⟩ := h (densePairs E i (a*n+1))
    (fun _ hz => dense_inside he hz)
    ((Sharp.Select.eps_mono (by rw [add_mul,one_mul]; omega : a*n+1 ≤ (a+1)*n)).trans hs)
  exact ⟨above E i (restore t R),fun _ hx => hx.1,return_bound hn hS hR,
    t,_,R,W,A,hM,fun x hx => hx.2⟩

#print axioms Acquired.restrict
#print axioms prepare_from_pairs

end Cyclic.Orders.Joint.Radix
end
