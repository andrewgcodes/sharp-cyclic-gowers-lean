import OrdersCoefficientsNearFourCorrect

/-! Apply weak PFR to the functions on the band modulo linear
readouts. The rank only multiplies a norm bound; it does not multiply
the number of coordinate-wise rounding choices. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E G I α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup G] [Fintype I] [Fintype α]
  {p : ℕ} [Fact (Nat.Prime p)] {π : E →+ G} {A L n : ℕ}
  {X : I → ZMod p × G} {φ : I × I → α}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype α] in
lemma classes (h : (metric π p).precise X φ 1) {a b c d : I} (he : φ (a,b) = φ (c,d)) :
    paired π X a b c d := by
  have hh := h _ _ he
  refine ⟨sub_eq_zero.mp hh.1,?_⟩
  have h' : Close π ((16*1:ℕ):ℝ) ((X a).2-(X b).2-((X c).2-(X d).2)) := hh.2
  simpa using h'

lemma size_subtype [Nonempty I] {S : I → Prop} (h : eps n ≤ Cube.pr S) :
    Fintype.card I ≤ 2^n * Fintype.card (Subtype S) := by
  rw [Cube.le_pr,eps,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm,← Balls.subsize,
    Counting.size,Counting.size] at h
  exact_mod_cast h

lemma sub_count {Y : Type} [Fintype Y] {a b : ℕ}
    (h : Fintype.card Y ≤ 2^a * Fintype.card I)
    {S : I → Prop} (hs : Fintype.card I ≤ 2^b * Fintype.card (Subtype S)) :
    Fintype.card Y ≤ 2^(a+b) * Fintype.card (Subtype S) := by
  rw [pow_add,mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ hs)

namespace Patch

variable [Nonempty I]
variable (P : Patch L π X)
def obs (i : Subtype P.S) := (linear P.θ).range.mkQ (P.v i)

omit [FiniteDimensional ℝ E] [Fintype α] in
lemma obs_diff (h : (metric π p).precise X φ 1)
    (a b c d : Subtype P.S) (he : φ (a,b) = φ (c,d)) :
    (X a).1-(X b).1 = (X c).1-(X d).1 ∧ P.obs a - P.obs b = P.obs c - P.obs d := by
  have hh := classes h he
  obtain ⟨z,_,_,hz⟩ := P.eqn a b c d hh
  refine ⟨hh.1,?_⟩
  unfold obs
  rw [← map_sub,← map_sub,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,hz.symm⟩

omit [Fintype α] in
lemma round (hπ : Far π 1) (h : (metric π p).precise X φ 1)
    (T : Subtype P.S → Prop) (i₀ : Subtype P.S) {r : ℕ} (u : Fin r → Subtype P.S)
    (c : Subtype P.S → Vec r) (hc : ∀ i, T i → ∀ j, |c i j| ≤ 1)
    (he : ∀ i, T i → P.obs i-P.obs i₀ = ∑ j, c i j • (P.obs (u j)-P.obs i₀))
    (hadd : ∀ a b d e, T a → T b → T d → T e →
      φ (a.val,b.val) = φ (d.val,e.val) → c a-c b = c d-c e)
    {M : ℕ}
    (hr : ∀ {E' G' I' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
      [FiniteDimensional ℝ E'] [AddCommGroup G'] [Fintype I'], (finrank ℝ E')^2 ≤ L →
      ∀ (ψ : E' →+ G'), Far ψ 1 → ∀ (f : I' → G') (R : I' → I' → I' → I' → Prop),
        (∀ a b c d, R a b c d → Close ψ 16 (f a - f b - (f c - f d))) →
        ∃ (g : I' → G') (U : Finset G'), (∀ x, Close ψ ((2:ℝ)^M) (f x - g x)) ∧
          U.card ≤ 2^M ∧ ∀ a b c d, R a b c d → g a - g b - (g c - g d) ∈ U) :
    ∃ (g : Subtype P.S → G) (U : Finset G), (∀ x, T x →
      Close π (2^L*((r:ℝ)+1)+2^M) ((X x).2-g x)) ∧ U.card ≤ 2^M ∧
      ∀ a b c d, T a → T b → T c → T d → φ (a.val,b.val) = φ (c.val,d.val) →
        g a-g b-(g c-g d) ∈ U := by
  let ψ := Correct.restrict π P.W
  have hψ : Far ψ 1 := fun z hz hnorm => Subtype.ext (hπ z hz hnorm)
  let R := fun a b c d : Subtype P.S =>
    T a ∧ T b ∧ T c ∧ T d ∧ φ (a.val,b.val) = φ (c.val,d.val)
  have hv (i) (hi : T i) : Correct.residual P.v i₀ u c i ∈ (linear P.θ).range :=
    Correct.in_range (he i hi)
  obtain ⟨f,hf,hf'⟩ := Correct.correction P.W (linear P.θ) P.thin π
    (fun a : Subtype P.S => (X a.val).2) P.v P.small T i₀ u c hc hv
  have hrel (a b c d) (hR : R a b c d) : Close ψ 16 (f a - f b - (f c - f d)) := by
    obtain ⟨ha,hb,hc,hd,hh⟩ := hR
    obtain ⟨z,hz,hπ,he⟩ := P.eqn a b c d (classes h hh)
    exact hf' a b c d ha hb hc hd (hadd a b c d ha hb hc hd hh) z hz hπ he
  obtain ⟨g,U,hg,hU,hu⟩ := hr P.dim ψ hψ f R hrel
  refine ⟨g,U,?_,hU,fun _ _ _ _ ha hb hc hd hh => hu _ _ _ _ ⟨ha,hb,hc,hd,hh⟩⟩
  intro i hi
  obtain ⟨z,hz,he⟩ := hg i
  have hh : Close π ((2:ℝ)^M) (f i - g i) := ⟨z.val,hz,he⟩
  simpa only [sub_add_sub_cancel] using (hf i hi).add hh

#print axioms round
end Patch
end Cyclic.Orders.NearFour.Metric
end
