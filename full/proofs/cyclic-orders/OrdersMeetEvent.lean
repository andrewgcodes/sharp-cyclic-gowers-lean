import OrdersClockTestUse
import OrdersShortNearFourEvent
import OrdersPartnersNearFour
import OrdersDenomNearFour
import OrdersReturnNearFourFreeze

/-! Simultaneous observations on the three roles can
be performed on a composite cycle. Only the image and regularity
of the integer list enter the proof. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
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


open NearFour.EventChain (doubling widen)

private lemma of_value {ι V : Type} [Fintype ι] {T : ι → V} {z : V}
    (hz : z ∈ Cube.values T) : ∃ i, T i = z := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hz
  exact ⟨i,hi⟩

def Stage (A B : ℕ) (s : Finset (Fin 3)) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ {p r : ℕ} [NeZero p], r ≤ A*n →
    ∀ T : ZMod p → Fin r → ℤ, Regular (A*n) T → (∀ x i, (T x i).natAbs ≤ 2^(A*n)) →
    ∀ {Ω I J X Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
      [Fintype J] [Nonempty J] [Fintype X] [Fintype Y],
      Fintype.card X ≤ 2^(A*n) → Fintype.card Y ≤ 2^(A*n) →
      ∀ (E : Ω → Prop), eps (A*n) ≤ pr E →
      ∀ (e : Fin 3 → Ω ≃ I × J) (u : Fin 3 → I → ZMod p → X) (v : Fin 3 → J → ZMod p → Y),
      ∃ (S : Finset (Fin r → ℤ)) (E' : Ω → Prop),
        S ⊆ Cube.values T ∧ (Cube.values T).card ≤ 2^(B*n)*S.card ∧
        (∀ z, E' z → E z) ∧ eps (B*n) ≤ pr E' ∧
        ∀ i ∈ s, ∀ z, E' z → ∀ x ∈ S-S, WordSplit (B*n) T (u i (e i z).1) (v i (e i z).2) x

theorem stages (h : SharedEvent) (A : ℕ) (ha : 1 ≤ A) (s : Finset (Fin 3)) :
    ∃ B : ℕ, A ≤ B ∧ Stage A B s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A,le_rfl,?_⟩
    intro n hn p r _ hr T ht hb Ω I J X Y _ _ _ _ _ _ _ _ hX hY E hE e u v
    exact ⟨Cube.values T,E,Subset.refl _,Nat.le_mul_of_pos_left _ (by positivity),
      fun _ hz => hz,hE,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,hB,hstage⟩ := ih
    obtain ⟨C,_,hC⟩ := h (A+B) (by omega)
    refine ⟨B+C,by omega,?_⟩
    intro n hn p r _ hr T ht hb Ω I J X Y _ _ _ _ _ _ _ _ hX hY E hE e u v
    obtain ⟨S,F,hS,hs,hF,hf,hold⟩ := hstage n hn hr T ht hb hX hY E hE e u v
    have hpos : S.Nonempty := by
      have hv : 0 < (Cube.values T).card := card_pos.mpr ⟨T 0,Cube.value_mem _ _⟩
      exact card_pos.mp (Nat.pos_of_mul_pos_left (hv.trans_le hs))
    have hsum := doubling ht hS hs
    rw [← add_mul] at hsum
    have hA : A*n ≤ (A+B)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hA
    let w := Function.invFun T
    have hw (x) (hx : x ∈ S) : T (w x) = x := by
      obtain ⟨y,rfl⟩ := of_value (hS hx)
      exact Function.invFun_eq ⟨_,rfl⟩
    have hsize (x) (hx : x ∈ S) (j) : (x j).natAbs ≤ 2^((A+B)*n) := by
      rw [← hw x hx]
      exact (hb _ _).trans hpow
    have hpair (P : I × J → Prop) : pr (fun z => P ((e i z).1,(e i z).2)) = pr P :=
      Ordered.pr_bij _ _
    obtain ⟨S',hS',hs',F',hF',hf',hword⟩ := hC hn (hr.trans hA) S hpos hsum hsize
      (fun z => (e i z).1) (fun z => (e i z).2) hpair F
      ((Kernel.eps_mono (Nat.mul_le_mul_right n (Nat.le_add_left B A))).trans hf)
      (fun a => u i a ∘ w) (fun b => v i b ∘ w)
      (fun _ => (card_le_univ _).trans (hX.trans hpow))
      (fun _ => (card_le_univ _).trans (hY.trans hpow))
    have hbc : C*n ≤ (B+C)*n := Nat.mul_le_mul_right n (Nat.le_add_left _ _)
    refine ⟨S',F',hS'.trans hS,?_,fun z hz => hF z (hF' z hz),
      (Kernel.eps_mono hbc).trans hf',?_⟩
    · rw [add_mul,pow_add,mul_assoc]
      exact hs.trans (Nat.mul_le_mul_left _ hs')
    intro j hj z hz x hx
    rcases mem_insert.mp hj with rfl|hj
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
      exact widen (split_formal T w hw _ _ (hword z hz a ha b hb)) hbc
    · have hx' : x ∈ S-S := by
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
        exact mem_sub.mpr ⟨_,hS' ha,_,hS' hb,rfl⟩
      exact widen (hold j hj z (hF' z hz) x hx') (Nat.mul_le_mul_right n (Nat.le_add_right _ _))


#print axioms stages
end Cyclic.Orders.Joint.Meet
end
