import OrdersBatchCharge

/-! The first nine partners are sampled inside the
same successful subset as the live row. The loss is a fixed
power of the subset density. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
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


variable (F : Family n W e f) (R : Rows s W f)

def key (F : Family n W e f) (a : Fin 9 → I) (x : I) (j : Fin 9) :=
  F.id x (Stack.others a x j)

def density (n s : ℕ) := s+(1+s*9)+n*9

omit [Fintype H] in
theorem freeze (S : I → Prop) (hS : eps s ≤ pr S)
    (P : (Fin 9 → I) → Prop) (hp : eps (1+s*9) ≤ pr P) :
    ∃ (a : Fin 9 → I) (c : Fin 9 → Idx n) (T : I → Prop), eps (density n s) ≤ pr T ∧
      ∀ x, T x → S x ∧ P (Stack.others a x) ∧ key F a x = c := by
  let Z := fun x a => S x ∧ P (Stack.others a x)
  have hh : eps (s+(1+s*9)) ≤ pr (fun z : I × (Fin 9 → I) => Z z.1 z.2) := by
    apply Return.join S Z hS
    intro x hx
    apply (hp.trans_eq (Cube.pr_shift_sub P (fun _ => x)).symm).trans
    exact pr_mono fun _ h => ⟨hx,h⟩
  obtain ⟨a,ha⟩ := Return.freeze Z hh
  have he : Fintype.card (Fin 9 → Idx n) = 2^(n*9) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  let σ := Fintype.equivFinOfCardEq he
  obtain ⟨c,hc⟩ := Return.pigeon _ (σ ∘ key F a) ha
  exact ⟨a,σ.symm c,_,hc,fun x hx => ⟨hx.1.1,hx.1.2,(σ.eq_symm_apply).mpr hx.2⟩⟩

#print axioms freeze
end Cyclic.Orders.Joint.Batch
end
