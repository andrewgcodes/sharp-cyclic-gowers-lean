import DenomExactGrowth

/-! Proposition 8.2 (exact cubes with a bounded image), conditional only
on the separate common-row result, Proposition 7.1. The alphabet bound
is imposed solely on the given domain, not on an ambient extension. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


theorem cube_count_congr {A : H → Prop} {f g : H → V}
    (h : ∀ x, A x → f x = g x) : cubeCount A f = cubeCount A g := by
  rw [← valid_count, ← valid_count]
  apply num_congr
  rintro ⟨x,a,b,c⟩
  have he (hu : internal A (x,a,b,c)) : delta f (x,a,b,c) = delta g (x,a,b,c) :=
    congrArg alt (funext fun i => h _ (hu i))
  rw [valid,valid]
  apply and_congr_right
  intro hu
  exact (delta_zero _ _ _ _ _).symm.trans
    ((iff_of_eq (congrArg (fun v => v = 0) (he hu))).trans (delta_zero _ _ _ _ _))

theorem bounded_extension (A : H → Prop) (f : H → V)
    (hk : 2 ≤ K) (hsize : Cyclic.symbols A f ≤ 2^n)
    (hc : size H^4/K ≤ cubeCount A f) :
    ∃ g : H → V, (∀ x, A x → g x = f x) ∧ len (values g) ≤ 2^n ∧
      size H^4/K ≤ cubeCount A g := by
  rw [← valid_count] at hc
  obtain ⟨u,hu⟩ := pr_exists (pr_pos hk hc)
  let x₀ := vertex base u
  have hx : A x₀ := hu.1 base
  let g := fun x => if A x then f x else f x₀
  have he : ∀ x, A x → g x = f x := fun x h => if_pos h
  refine ⟨g,he,?_,?_⟩
  · have hs : values g ⊆ (univ.filter A).image f := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      by_cases h : A x
      · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,(he x h).symm⟩
      · exact mem_image.mpr ⟨x₀,mem_filter.mpr ⟨mem_univ _,hx⟩,(if_neg h).symm⟩
    have ht : (values g).card ≤ 2^n := (card_le_card hs).trans hsize
    unfold len
    exact_mod_cast ht
  · rw [cube_count_congr he,← valid_count]
    exact hc

/-- The row hypothesis contains no appeal to the conclusion on cubes.
All remaining inputs, including §7.1, are proved by the imported modules. -/
theorem exact_result (rows : Rows) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n : ℕ) (K : ℝ),
      2 ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ cubeCount A q → Result A q K C (n^C) (n^C) := by
  obtain ⟨a,hierarchy⟩ := H6.hierarchy
  obtain ⟨b,hrows⟩ := rows a
  obtain ⟨C,hC,hpow⟩ := uniform_budget a b
  refine ⟨C,?_⟩
  intro H V _ _ _ _ A q n K hn hk hkn hsize he
  obtain ⟨f,hq,hf,hc⟩ := bounded_extension A q hk hsize he
  obtain ⟨g,B,P,D,T,ha,hp,hd,ht,hz,herr,_,hw,hb,hD,hB,hdef,hg,hrow,hpair⟩ :=
    hierarchy H V A f K hk hc
  have hcover := hrows H V n K (values f) B P D hn hk hkn hf hp hd hz herr hw hb hD hB hdef hpair
  have hr := stages hn hk hkn hf ha hp hd ht herr hw hg hrow hcover
  exact (hr.mono hk hC (hpow n hn).1 (hpow n hn).2).restrict (fun x hx => ⟨hx,hq x hx⟩)

/-- At least N/K^C points of A land in an integral box of rank at most
n^C with coefficient magnitudes at most 2^(n^C). -/
theorem exact_cubes (rows : Rows) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n : ℕ) (K : ℝ),
      2 ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ cubeCount A q →
      ∃ d ≤ n^C, ∃ (P : Fin d → V) (S : Finset H), size H/K^C ≤ len S ∧
        ∀ x ∈ S, A x ∧ ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^(n^C)) ∧
          q x = ∑ j, z j • P j :=
  exact_result rows

#print axioms bounded_extension
#print axioms exact_cubes

end Cyclic.Denom.Exact
end
