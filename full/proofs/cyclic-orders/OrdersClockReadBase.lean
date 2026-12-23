import OrdersClockReadPrime

/-! The natural representatives of the small cycle
have two possible carries. Apply the integer radix theorem to
this one coordinate and keep the digit defects jointly. -/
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



def value (x : ZMod m) (_ : Fin 1) : ℤ := x.val

lemma simple (hn : 1 ≤ n) : Regular n (value (m:=m)) := by
  let : DecidableEq (Fin 1 → ℤ) := fun a b => Classical.propDecidable (a=b)
  let g := fun c : Bool => fun _ : Fin 1 => if c then (0:ℤ) else m
  have h : Cube.values (defect (value (m:=m))) ⊆ univ.image g := by
    intro v hv
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hv
    apply mem_image.mpr
    refine ⟨carry a b,mem_univ _,?_⟩
    funext i
    change (if carry a b then (0:ℤ) else m) = (a.val:ℤ)+b.val-(a+b).val
    rw [← Nat.cast_add,addition a b,Nat.cast_add,add_sub_cancel_left]
    by_cases hc : carry a b = true <;> simp [hc]
  apply (card_le_card h).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_bool]
  exact le_self_pow₀ (by decide) (by omega)

def Radix (n : ℕ) (a : Fin r → ℕ) (z : ZMod m → Fin r → ℤ) :=
  r ≤ n ∧ (∀ x j, (z x j).natAbs ≤ 2^n) ∧ Regular n z ∧
    ∀ x, (x.val:ℤ) = ∑ j, z x j * (a j:ℤ)

theorem digits : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m : ℕ} [NeZero m], 2 ≤ n → m ≤ 2^(n^2+1) →
    ∃ r : ℕ, ∃ a : Fin r → ℕ, ∃ z : ZMod m → Fin r → ℤ, Radix (C*n) a z := by
  obtain ⟨C,hC,h⟩ := NearFour.Anchor.radix 2 (by decide)
  refine ⟨C,hC,?_⟩
  intro n m _ hn hm
  have hw : (∏ _ : Fin 1, (1+m)) ≤ (2:ℕ)^(2*n^2) := by
    simp only [prod_const,card_univ,Fintype.card_fin,pow_one]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n^2+1+1 ≤ 2*n^2 by nlinarith))
    rw [pow_succ]
    have : 1 ≤ m := NeZero.pos m
    omega
  obtain ⟨r,i,a,z,hr,_,hz,hreg,he⟩ := h n hn (by omega : 1 ≤ 2*n)
    (fun _ => m) (value (m:=m)) hw (fun x _ => by simpa only [value,Int.natAbs_natCast] using x.val_lt.le)
      (simple (by omega))
  refine ⟨r,a,z,hr,hz,hreg,?_⟩
  intro x
  have hh := congrFun (he x) 0
  simp only [value,Finset.sum_apply,Pi.smul_apply,show ∀ j, i j = 0 from
    fun _ => Subsingleton.elim _ _,Pi.single_eq_same,smul_eq_mul] at hh
  exact hh

#print axioms digits
end Cyclic.Orders.Joint.Digits
end
