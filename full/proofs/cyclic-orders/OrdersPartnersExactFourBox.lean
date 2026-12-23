import OrdersDropExactFourDefs
import OrdersNetworkNearFourBox

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fresh
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise Real
open U3Network Denom.Exact
open Cube (len)
variable {p d R h a n m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

abbrev Digit (R : ℕ) := Fin (2*R+1)
abbrev Raw (d R : ℕ) := Fin d → Digit R

def intVec (z : Raw d R) (i : Fin d) : ℤ := (z i).val - (R:ℤ)

lemma intVec_bound (z : Raw d R) (i : Fin d) : (intVec z i).natAbs ≤ R := by
  have hi := (z i).isLt
  unfold intVec
  omega

lemma intVec_inj : Function.Injective (intVec (d := d) (R := R)) := by
  intro x y he
  funext i
  have hi := congrFun he i
  unfold intVec at hi
  exact Fin.ext (by omega)

lemma intVec_surj (v : Fin d → ℤ) (hv : ∀ i, (v i).natAbs ≤ R) :
    ∃ z : Raw d R, intVec z = v := by
  refine ⟨fun i => ⟨(v i + (R:ℤ)).toNat,by have := hv i; omega⟩,?_⟩
  funext i
  have := hv i
  simp only [intVec]
  omega

lemma card_raw (d R : ℕ) : Fintype.card (Raw d R) = (2*R+1)^d := by
  simp [Raw,Digit]

def paint (P : Fin d → G) (R : ℕ) := (Law.unif (Raw d R)).map (fun z => ev P (intVec z))

lemma paint_small (P : Fin d → G) (R : ℕ) :
    Supported (paint P R) (Mask.box P R) := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := (Law.map_support _ _ _).mp hx
  exact ⟨_,intVec_bound z,rfl⟩

lemma paint_entropy (P : Fin d → G) (R : ℕ) :
    (paint P R).H ≤ d * Real.log (2*R+1) := by
  apply (Mask.ent_map_le _ _).trans
  rw [Law.unif_H,card_raw,Nat.cast_pow,Real.log_pow]
  push_cast
  exact le_rfl

omit [Fintype G] in
lemma ev_add (P : Fin d → G) (z w : Fin d → ℤ) : ev P (z+w) = ev P z + ev P w := by
  simp only [ev,Pi.add_apply,add_smul,sum_add_distrib]

lemma entropy_shift (P : Fin d → G) (X : Law G) (R : ℕ)
    (hx : Supported X (Mask.box P h)) :
    (paint P R).cost X ≤ d*Real.log ((2*((R:ℝ)+h)+1)/(2*R+1)) := by
  have hc (x : G) : ∃ v : Fin d → ℤ, (∀ i, (v i).natAbs ≤ h) ∧
      (0 < X.mass x → x = ev P v) := by
    by_cases hp : 0 < X.mass x
    · obtain ⟨v,hv,he⟩ := hx x hp
      exact ⟨v,hv,fun _ => he⟩
    exact ⟨0,by simp,fun e => (hp e).elim⟩
  choose lift hl he using hc
  let U := Law.unif (Raw d R)
  let Q := X.prod U
  have hd (z : G × Raw d R) : ∃ y : Raw d (R+h), intVec y = intVec z.2 + lift z.1 :=
    intVec_surj _ (fun i => (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (intVec_bound _ _) (hl _ _)))
  choose Y hY using hd
  let S := fun z => ev P (intVec (Y z))
  have hi : Q.MI S Prod.fst ≤ Q.MI Y Prod.fst :=
    Q.MI_coarsen (fun _ _ e => congrArg (fun z => ev P (intVec z)) e) (fun _ _ e => e)
  have hcond : Q.cond Y Prod.fst = U.H := by
    have hh : Q.cond Y Prod.fst = Q.cond Prod.snd Prod.fst := by
      apply Law.ent_cond_inj
      intro a b hab
      rw [← intVec_inj.eq_iff, hY a,hY b,hab,add_left_inj,intVec_inj.eq_iff]
    exact hh.trans (X.cond_fresh U (fun z => z))
  have hcond' : Q.cond S Prod.fst = (paint P R).H := by
    let f := fun z : Raw d R => ev P (intVec z)
    have hh : Q.cond S Prod.fst = Q.cond (f ∘ Prod.snd) Prod.fst := by
      apply Law.ent_cond_inj
      intro a b hab
      simp only [S,hY,ev_add,hab,add_left_inj,f,Function.comp_apply]
    rw [hh]
    have hmap : Q.map ((f ∘ Prod.snd) ⊗ᵥ Prod.fst) = (paint P R).prod X := by
      apply Law.avg_ext
      intro a
      simp only [Q,paint,Law.avg_map,Law.avg_prod,pair,f,Function.comp_apply,U]
      rw [Law.avg_swap]
    rw [Law.cond,Law.ent,hmap,Law.prod_H,Law.ent,Law.prod_fst,add_sub_cancel_right]
  have hsum : Q.ent S = ((paint P R).conv X).H := by
    unfold Law.ent
    rw [Law.conv_comm]
    apply congrArg Law.H
    apply Law.avg_ext
    intro a
    simp only [Q,S,Law.avg_map,Law.avg_prod,hY,ev_add,paint,Law.avg_conv,U]
    apply Law.avg_congr
    intro x hx
    rw [← he x hx]
    simp only [add_comm]
  rw [Law.MI_as_drop,Law.MI_as_drop,hcond,hcond',hsum] at hi
  refine hi.trans ((sub_le_sub (Q.ent_card Y) (le_refl U.H)).trans ?_)
  unfold U
  rw [Law.unif_H,card_raw,card_raw,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast
  rw [Real.log_div (by positivity) (by positivity),mul_sub]

#print axioms entropy_shift

end Cyclic.Orders.NearFour.Exact.Fresh
end
