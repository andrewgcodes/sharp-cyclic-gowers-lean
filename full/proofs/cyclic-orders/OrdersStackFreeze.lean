import OrdersStackRead

/-! Fix the nine sums, then the nine defect prototypes,
on a popular set. The loss is independent of the requested word
precision. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



variable [AddCommGroup H] {f : I → H → ℝ} (F : Family n W e f)

def others (a : Fin 9 → I) (x : I) := a - fun _ => x

def key (a : Fin 9 → I) (x : I) (i : Fin 9) := F.id x (others a x i)

omit [Fintype H] in
theorem fixed (P : (Fin 9 → I) → Prop) (hp : 99/100 ≤ pr P) :
    ∃ (a : Fin 9 → I) (c : Fin 9 → Idx n) (S : I → Prop), eps (1+n*9) ≤ pr S ∧
      ∀ x, S x → P (others a x) ∧ key F a x = c := by
  have hh : eps 1 ≤ pr (fun z : I × (Fin 9 → I) => P (others z.2 z.1)) := by
    apply Cube.pr_fubini (fun x a => P (others a x))
    intro x
    exact (show eps 1 ≤ (99:ℝ)/100 by norm_num [eps]).trans
      (hp.trans_eq (Cube.pr_shift_sub P (fun _ => x)).symm)
  obtain ⟨a,ha⟩ := Return.freeze (fun (x : I) (a : Fin 9 → I) => P (others a x)) hh
  have he : Fintype.card (Fin 9 → Idx n) = 2^(n*9) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  let σ := Fintype.equivFinOfCardEq he
  obtain ⟨i,hi⟩ := Return.pigeon (fun x => P (others a x)) (σ ∘ key F a) ha
  refine ⟨a,σ.symm i,_,hi,fun x hx => ⟨hx.1,?_⟩⟩
  exact (σ.eq_symm_apply).mpr hx.2

#print axioms fixed
end Cyclic.Orders.Joint.Stack
end
