import OrdersCoefficientsCompanionReflect

/-! The sharp rank bound and a single signed minor are applied to the
same integer vectors, on the same final subset. The dimension d of the
allowed error progression enters additively with coefficient one. -/
noncomputable section
namespace Cyclic.Orders.Companion.Height
open Finset Module Sharp Denom.Exact
open Coefficients (event)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

def budget (k c L : ℕ) := (outSize (rowSize k (L^c) L (L^c)))^5

lemma growth (k c : ℕ) : Growth (budget k c) := by
  have l := Growth.base
  have u := l.pow c
  have h : Growth (fun L => rowSize k (L^c) L (L^c)) :=
    ((Growth.const 2).add (u.add l)).add (((Growth.const k).add u).add (Growth.const 1))
  exact (h.add ((h.pow 5).add h)).pow 5

lemma bit_bound {k c L r d : ℕ} (hr : r ≤ L^c) (hd : d ≤ L) :
    (outSize (rowSize k r d (L^c)))^5 ≤ budget k c L := by
  have h : rowSize k r d (L^c) ≤ rowSize k (L^c) L (L^c) := by unfold rowSize; omega
  exact Nat.pow_le_pow_left (Nat.add_le_add h (Nat.add_le_add (Nat.pow_le_pow_left h _) h)) _

theorem dyadic (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^L →
        eps n ≤ pr (event (k := k) A q (IBox L P)) →
        ∃ (S : H → Prop) (r : ℕ) (u : Fin r → H) (D : ℕ),
          (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧ r ≤ d + C*n^(k-1) ∧
          (∀ i, S (u i)) ∧ 0 < D ∧ D ≤ 2^(L^C) ∧
          ∀ x, S x → IBox (L^C) (fun i => (D:ℚ)⁻¹ • q (u i)) (q x) := by
  obtain ⟨c,hc,hmodel⟩ := marked_model k
  obtain ⟨a,_,hsim⟩ := Return.simultaneous k
  obtain ⟨b,hb⟩ := growth k c
  let C := a*c + a*c^(k-1) + b + 1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L d hn hl hd H V _ _ _ _ A q P hsym h
  obtain ⟨T,r,U,ht,hr,hu,he⟩ := hmodel hn hl hd A q P hsym h
  let E := event (k := k) T q (IBox (L^c) P)
  obtain ⟨v,Y,W,hw,hq,hv,hW⟩ := project T q E U P hu (fun _ h => h)
  obtain ⟨S,hs,hpr,hS⟩ := hsim (hn.trans (Nat.le_mul_of_pos_left _ hc)) T E
    (fun _ h => h.1) he
  have hcoord := hS (fun x => Short.rat (v x)) W hW
  let N := outSize (rowSize k r d (L^c))
  have hN : 2+(r+d) ≤ N :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨s,hs',u,D,hanch,hD,hbits,hfit⟩ := Return.fixed_minor_readout
    (by omega : 2 ≤ N) (by omega) S q v Y (fun x hx => hv x (hs x hx))
    (fun x hx => hq x (hs x hx)) hcoord
  have hheight : N^5 ≤ L^C :=
    (bit_bound hr hd).trans ((hb _ (hn.trans hl)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold C; omega)))
  rw [← mul_assoc] at hpr
  refine ⟨S,s,u,D,fun x hx => ht _ (hs _ hx),
    (eps_le (Nat.mul_le_mul_right _ (by unfold C; omega : a*c ≤ C))).trans hpr,
    hs'.trans ?_,hanch,hD,hbits.trans (Nat.pow_le_pow_right (by decide) hheight),
    fun x hx => (hfit x hx).mono hheight⟩
  rw [mul_pow,← mul_assoc,add_comm]
  exact Nat.add_le_add hw (Nat.mul_le_mul_right _ (by unfold C; omega))

#check dyadic
#print axioms dyadic
end Cyclic.Orders.Companion.Height
end
