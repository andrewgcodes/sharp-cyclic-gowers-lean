import OrdersCoefficientsCompression
import OrdersCoefficientsInduction

/-! Unconditional metric heights at the initial orders. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n m t d : ℕ}

namespace Single
theorem fit (B : Balls V) (A : H → Prop) (f : H → V) (P : Fin d → V)
    (hn : 2 ≤ n) (hm : n ≤ m) (hd : d ≤ m) (hsy : symbols A f ≤ 2^m)
    (hq : eps (8*n) ≤ pr (quad (Thick B t (RBox m P)) A f)) :
    ∃ (S : H → Prop) (r : ℕ) (W : Fin r → V),
      (∀ i, S i → A i) ∧ eps (loss*n) ≤ pr S ∧
      r ≤ budget m ∧ (∀ j, source A f P (W j)) ∧
      ∀ i, S i → Thick B (budget m*t) (RBox (budget m) W) (f i) := by
  have he : eps (8*n) ≤ pr (quad ((combined B t m P).near 1) A f) :=
    hq.trans (Cube.pr_mono (fun _ h =>
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,to_combined h.2.2.2.2⟩))
  obtain ⟨S,x,T,hS,hpr,hx,hT,hz,hspan⟩ := compress _ hn hm hsy he
  obtain ⟨Y,hY,hy⟩ := span_sources (P := P) hx hz
  refine ⟨S,_,flatten Y,hS,hpr,?_,?_,?_⟩
  · unfold budget
    omega
  · intro i
    rcases hY (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 with ⟨u,hu,he⟩|h
    · exact Or.inl ⟨u,hS _ hu,he⟩
    · exact Or.inr h
  · intro i hi
    exact (spans_near (hspan i hi)).mono
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (fun _ hu => (signed_subst hy hu).mono (by unfold budget; omega))

def equiv (H : Type) : H ≃ (Fin 1 → H) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => congrArg f (Subsingleton.elim 0 i)

omit [AddCommGroup V] in
lemma source_iso {X Y : Type} (e : X ≃ Y) {A : Y → Prop} {f : Y → V} {P : Fin d → V}
    {z : V} (h : source (A ∘ e) (f ∘ e) P z) : source A f P z := by
  rcases h with ⟨i,hi,he⟩|h
  · exact Or.inl ⟨e i,hi,he⟩
  · exact Or.inr h

omit [AddCommGroup V] in
lemma symbols_iso {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (A : Y → Prop)
    (f : Y → V) : symbols (A ∘ e) (f ∘ e) ≤ symbols A f := by
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨e i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
end Single

theorem capture_one : Capture 1 := by
  obtain ⟨a,ha⟩ := Single.growth
  let C := Single.loss+a+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B _ S f P hsym hS hlines
  let e := Single.equiv H
  have he : Return.Axis e 0 := ⟨fun _ => rfl,fun i hi => (hi (Subsingleton.elim i _)).elim⟩
  have hq := hlines 0 e he n le_rfl (S ∘ e) (fun _ h => h)
    (hS.trans_eq (Completion.iso e S).symm)
  obtain ⟨T,r,W,ht,hpr,hr,hw,hfit⟩ := Single.fit B (S ∘ e) (f ∘ e) P hn hm hd
    ((Single.symbols_iso e S f).trans hsym) hq
  have hc : Single.budget m ≤ m^C :=
    (ha _ (by omega)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  refine ⟨T ∘ e.symm,r,W,?_,?_,hr.trans hc,fun i => Single.source_iso e (hw i),?_⟩
  · intro x hx
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ht (e.symm x) hx
  · exact (eps_le (Nat.mul_le_mul_right n (by unfold C; omega))).trans
      (hpr.trans_eq (Completion.iso e.symm _).symm)
  · intro x hx
    have hh := hfit (e.symm x) hx
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at hh
    exact hh.mono (Nat.mul_le_mul_right _ hc) (fun _ hy => hy.mono hc)

theorem height_two : RationalHeight 2 := height_step capture_one height_one
theorem integral_two : IntegralHeight 2 := integral_of_rational height_two

#print axioms capture_one
#print axioms integral_two
end Cyclic.Orders.Coefficients
end
