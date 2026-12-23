import OrdersMomentsExactFourPrimal

/-! The kernel is saturated on the rational span of a large fibre.
A single surviving nonzero value would yield p disjoint translates
of that fibre, all represented by bounded grid words. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d : ℕ} [Fact (Nat.Prime p)] {U : Fin d → ZMod p} {S : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] {M : ZMod p → V}

lemma grid_injective (h : 1 ∈ Set.range U) : Function.Injective (gridLift U) := by
  obtain ⟨i,hi⟩ := h
  intro x y he
  have hh := congrArg (fun z : ℤ => (z:ZMod p)) (congrFun he i)
  simpa [gridLift,hi,rep_cast] using hh

theorem kernel (hu : 1 ∈ Set.range U) (hm : Respects U M)
    (hS : ∀ s ∈ S, M s = 0) (hlarge : (2*d+5)^d < S.card)
    {x : ZMod p} (hx : rat d (gridLift U x) ∈ fibre U S) : M x = 0 := by
  by_contra hne
  obtain ⟨Γ,hΓ,hΓ₀⟩ := hm
  let L := (aligned U) ⊓ Γ.comap (LinearMap.inl ℤ (Z d) V)
  have hL (s) (hs : s ∈ S) : gridLift U s ∈ L := by
    refine ⟨aligned_lift _ _,?_⟩
    change (gridLift U s,(0:V)) ∈ Γ
    simpa only [hS s hs] using hΓ s
  have hspan (j : ZMod p) : rat d ((j.val:ℤ) • gridLift U x) ∈ fibre U S := by
    rw [map_smul]
    exact (fibre U S).smul_mem _ hx
  choose w hw hw' using fun j => representative L hL _ (hspan j)
  let v := fun t : ZMod p × ↥S => ((t.1.val:ℤ) • gridLift U x - w t.1) + gridLift U t.2
  have hv (t : ZMod p × ↥S) : v t ∈ aligned U :=
    (aligned U).add_mem ((aligned U).sub_mem ((aligned U).smul_mem _ (aligned_lift _ _))
      (hw t.1).1) (aligned_lift _ _)
  have hΓv (t : ZMod p × ↥S) : (v t,t.1 • M x) ∈ Γ := by
    have h₁ : (w t.1,(0:V)) ∈ Γ := (hw t.1).2
    have h₂ : (gridLift U t.2,(0:V)) ∈ Γ := (hL t.2 t.2.property).2
    have h := Γ.add_mem (Γ.sub_mem (Γ.smul_mem (t.1.val:ℤ) (hΓ x)) h₁) h₂
    have he : (t.1.val:ℤ) • M x = t.1 • M x := by
      rw [← Int.cast_smul_eq_zsmul (ZMod p),Int.cast_natCast,ZMod.natCast_zmod_val]
    simpa only [Prod.smul_mk,Prod.mk_sub_mk,Prod.mk_add_mk,sub_zero,add_zero,he] using h
  have hi : Function.Injective v := by
    intro a b he
    have hz := Γ.sub_mem (hΓv a) (hΓv b)
    rw [Prod.mk_sub_mk,he,sub_self] at hz
    have h := hΓ₀ _ hz
    rw [← sub_smul,smul_eq_zero] at h
    have h₁ := sub_eq_zero.mp (h.resolve_right hne)
    apply Prod.ext h₁
    apply Subtype.ext
    apply grid_injective hu
    unfold v at he
    rw [h₁] at he
    exact add_left_cancel he
  have hb (t : ZMod p × ↥S) (i) : |v t i| ≤ ((d:ℤ)+1)*p := by
    rw [add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hw' t.1 i) (rep_abs _))
  have hcount := bounded_count v hi hv hb
  rw [Fintype.card_prod,ZMod.card,Fintype.card_coe] at hcount
  exact hlarge.not_ge (Nat.le_of_mul_le_mul_left hcount (NeZero.pos p))

#print axioms kernel
end Saturate
end Cyclic.Orders.NearFour.Exact
end
