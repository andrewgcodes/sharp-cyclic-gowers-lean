import SharpPartnersWave

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {H J ι : Type} [AddCommGroup H] [Fintype H] [Fintype J] [Fintype ι]
  {d n p : ℕ}
  {lab : ι → Z d} {F : ι → H → ℂ} {χ : ι → J → ℂ}

variable [AddCommGroup J] {C : J →+ H} {f : H → ℂ}

/-- The base, averaging group and index set may all be different. -/
structure Representation (C : J →+ H) (f : H → ℂ) (F : ι → H → ℂ)
    (χ : ι → J → ℂ) : Prop where
  expand : ∀ x t, f (x + C t) = ∑ i, F i x * χ i t
  unit : ∀ i, χ i 0 = 1
  mul : ∀ i x y, χ i (x+y) = χ i x * χ i y
  pair : ∀ i j, (𝔼 t, χ i t * conj (χ j t)) = if i = j then 1 else 0

omit [Fintype H] in
theorem Representation.inner (h : Representation C f F χ) (x y : H) (w : J) :
    (𝔼 t, f (x+C t) * conj (f (y+C (w+t)))) =
      ∑ i, F i x * conj (F i y) * conj (χ i w) := by
  have h₀ (i j t) :
      F i x * χ i t * conj (F j y * (χ j w * χ j t)) =
        (F i x * conj (F j y) * conj (χ j w)) * (χ i t * conj (χ j t)) := by
    simp only [map_mul]
    ring
  simp only [h.expand,h.mul,map_sum,sum_mul_sum,h₀,expect_sum_comm,← mul_expect,h.pair,
    mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,if_true]

omit [Fintype H] in
lemma Representation.norms (h : Representation C f F χ) (x : H) :
    (∑ i, prob F i x) = 𝔼 t, ‖f (x+C t)‖^2 := by
  have hh := h.inner x x 0
  simp only [h.unit,map_one,mul_one,zero_add,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,← Complex.ofReal_expect] at hh
  exact Complex.ofReal_inj.mp hh.symm

omit [Fintype H] in
lemma Representation.bessel (h : Representation C f F χ) (hf : ∀ x, ‖f x‖ ≤ 1) : Bessel F := by
  intro x
  rw [h.norms]
  exact expect_le univ_nonempty fun _ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hf _) _).trans_eq (one_pow _)

variable {X : Type} [AddCommGroup X] [Fintype X]
  {A : X →+ H} {B : J →+ X}

def total (A : X →+ H) (B : J →+ X) (f : H → ℂ) :=
  𝔼 z, Gowers.U 2 (fun x => 𝔼 t, Gowers.delta (A z) f (x + A (B t))) ^ 4

omit [Fintype X] [Fintype H] in
lemma Representation.wave (h : Representation (A.comp B) f F χ) (z : X) (w : J) :
    (fun x => 𝔼 t, Gowers.delta (A (z+B w)) f (x + A (B t))) =
      Partners.wave F χ (A z) w := by
  funext x
  have hr := h.inner x (x+A z) w
  simp only [AddMonoidHom.comp_apply,map_add] at hr
  rw [Partners.wave,← hr]
  apply expect_congr rfl
  intro t _
  rw [Gowers.delta,map_add,show x+A (B t)+(A z+A (B w)) = x+A z+(A (B w)+A (B t)) by abel]

/-- Averaging the original shift once more in the image of B costs
nothing. Fourier expansion in this extra variable selects the balanced
quadruples, and Cauchy-Schwarz removes the simultaneous translation. -/
theorem total_bound (h : Representation (A.comp B) f F χ) (ho : Orthogonal lab χ) :
    total A B f ≤ count lab F := by
  let u := fun z => Gowers.U 2 (fun x => 𝔼 t, Gowers.delta (A z) f (x + A (B t))) ^ 4
  have hinv (w : J) : (𝔼 z, u (z+B w)) = total A B f :=
    Fintype.expect_equiv (Equiv.addRight (B w)) _ u fun _ => rfl
  have he : total A B f = 𝔼 z, 𝔼 w, u (z+B w) := by
    rw [expect_comm]
    simp only [hinv,Fintype.expect_const]
  rw [he]
  apply expect_le univ_nonempty
  intro z _
  simp only [u,h.wave]
  exact wave_bound ho F _

#print axioms Representation.bessel
#print axioms total_bound

end Cyclic.Sharp.Partners
end
