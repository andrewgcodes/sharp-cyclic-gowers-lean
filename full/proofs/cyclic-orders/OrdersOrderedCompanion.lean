import OrdersOrderedCompanionAvoid

/-! A scalar packing obstruction for bounded integral progressions.

A pattern records the subset and all its bounded coefficients. An
integer functional can be chosen simultaneously for every pattern
with fewer generators than the ambient dimension. When a pattern
actually occurs, every rational relation among its coefficient rows
must then hold among the original vector labels. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false

variable {H I J : Type} {k d N : ℕ}


namespace Packing
variable [Fintype J]

def vectors (q : J → I → ℤ) : (J → ℚ) →ₗ[ℚ] (I → ℚ) :=
  Fintype.linearCombination ℚ (fun x i => (q x i : ℚ))

def witness (q : J → I → ℤ) (a : J → Fin d → ℤ) (v : I → ℚ) : Prop :=
  ∃ c : J → ℚ, vectors a c = 0 ∧ vectors q c = v

variable [Fintype I]

theorem vanish {q : J → I → ℤ} {a : J → Fin d → ℤ} {w : I → ℤ} {g : Fin d → ℝ}
    (h : ∀ x, (pack w (q x) : ℝ) = ∑ i, (a x i : ℝ)*g i)
    (v : I → ℚ) (hv : witness q a v) : dot w v = 0 := by
  obtain ⟨c,hc,rfl⟩ := hv
  let D := Fintype.linearCombination ℚ g
  have hD (x) : D (fun i => (a x i : ℚ)) = (pack w (q x) : ℝ) := by
    rw [h]
    simp only [D,Fintype.linearCombination_apply,← Rat.cast_smul_eq_qsmul ℝ,
      smul_eq_mul,Rat.cast_intCast]
  have he : (dot w (vectors q c) : ℝ) = D (vectors a c) := by
    rw [show vectors q c = ∑ x, c x • (fun i => (q x i : ℚ)) from rfl,
      show vectors a c = ∑ x, c x • (fun i => (a x i : ℚ)) from rfl,
      map_sum, map_sum]
    simp only [map_smul,dot_int,hD,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul,
      Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  rw [hc,map_zero] at he
  exact_mod_cast he

omit [Fintype I] in
theorem rank_bound (q : J → I → ℤ) (a : J → Fin d → ℤ)
    (h : ∀ v, witness q a v → v = 0) :
    finrank ℚ (Submodule.span ℚ (Set.range fun x i => (q x i : ℚ))) ≤ d := by
  have hker : (vectors a).ker ≤ (vectors q).ker := by
    intro c hc
    exact h _ ⟨c,hc,rfl⟩
  have h1 := (vectors a).finrank_range_add_finrank_ker
  have h2 := (vectors q).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hker
  have h4 := (vectors a).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at h4
  rw [← Fintype.range_linearCombination]
  change finrank ℚ (vectors q).range ≤ d
  omega

abbrev Digit (N : ℕ) := ↥(Finset.Icc (-(N:ℤ)) (N:ℤ))
abbrev Pattern (H I : Type) [Fintype I] (N : ℕ) :=
  Σ S : Finset H, Σ d : Fin (Fintype.card I), (↥S → Fin d.val → Digit N)

def test (q : H → I → ℤ) (p : Pattern H I N) (v : I → ℚ) : Prop :=
  witness (J := ↥p.1) (d := p.2.1.val) (fun x => q x.val) (fun x i => (p.2.2 x i).val) v

theorem restricted (q : H → I → ℤ) (w : I → ℤ)
    (hw : ∀ p : Pattern H I N, (∀ v, test q p v → dot w v = 0) →
      ∀ v, test q p v → v = 0)
    (S : Finset H) (d : ℕ) (g : Fin d → ℝ)
    (hs : ∀ x ∈ S, ∃ a : Fin d → ℤ, (∀ i, (a i).natAbs ≤ N) ∧
      (pack w (q x) : ℝ) = ∑ i, (a i : ℝ)*g i) :
    finrank ℚ (Submodule.span ℚ ((fun x i => (q x i : ℚ)) '' (S : Set H))) ≤ d := by
  by_cases hd : d < Fintype.card I
  · choose a ha he using fun x : S => hs _ x.property
    let T : ↥S → Fin d → Digit N := fun x i => ⟨a x i,mem_Icc.mpr (by have := ha x i;omega)⟩
    let p : Pattern H I N := ⟨S,⟨d,hd⟩,T⟩
    have h := rank_bound (fun x : S => q x.val) a (hw p (vanish (g := g) he))
    have hr : Set.range (fun (x : S) i => (q x.val i : ℚ)) =
        (fun x i => (q x i : ℚ)) '' (S : Set H) := by
      ext v
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
    rwa [hr] at h
  · exact (Submodule.finrank_le _).trans ((Module.finrank_pi ℚ).le.trans (not_lt.mp hd))

end Packing

theorem scalar_pack [Fintype H] [Fintype I] (q : H → I → ℤ) (N : ℕ) :
    ∃ f : (I → ℤ) →+ ℤ, ∀ (S : H → Prop) (d : ℕ) (g : Fin d → ℝ),
      (∀ x, S x → ∃ a : Fin d → ℤ, (∀ i, (a i).natAbs ≤ N) ∧
        (f (q x) : ℝ) = ∑ i, (a i : ℝ)*g i) →
      finrank ℚ (Submodule.span ℚ ((fun x i => (q x i : ℚ)) '' {x | S x})) ≤ d := by
  obtain ⟨w,hw⟩ := Packing.avoid_family (Packing.test (N := N) q)
  refine ⟨Packing.pack w,fun S d g h => ?_⟩
  have hs : {x | S x} = (↑(univ.filter S) : Set H) := by ext; simp
  rw [hs]
  exact Packing.restricted q w hw _ d g (fun x hx => h x (mem_filter.mp hx).2)

#check scalar_pack
#print axioms scalar_pack
#check scalar_exact
#print axioms scalar_exact

end Cyclic.Orders.Companion
end
