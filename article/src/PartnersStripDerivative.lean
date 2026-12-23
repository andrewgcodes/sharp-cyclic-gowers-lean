import PartnersStripLabels

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


def goodPairs (g : G → ℝ) (U : G → G → ℝ) (v : G → G → ℝ) (T : G → Finset ℝ) :=
  pr (fun z : G × G => Cube.deriv g z.2 z.1 - U z.2 z.1 - v z.2 z.1 ∉ T z.2) ≤ ε

def residualBits (m : ℕ) := 4*m + (fee m + (fee m + (fee m+20+fee m)))

theorem variable_labels (hf : Few m F) (hdef : ∀ f ∈ F, LowDefect m f)
    (hd : d ≤ m) (hp : ∀ i, LowDefect m (P i)) (hw : ∀ a b i, (ω a b i).natAbs ≤ 2^m)
    (ht : ∀ a, Few m (T a)) (hU : ∀ a, LowDefect m (U a))
    (he : ∀ a b, Few m (values (approxError U P ω a b)))
    (hrow : ∀ a, rowEquation (Cube.deriv g a) (U a) F (T a)) :
    ∃ (x₀ : G) (W : G → G → ℝ) (C : G → Finset ℝ), (∀ x, W x ∈ F) ∧
      (∀ a, Few (residualBits m) (C a)) ∧
      goodPairs (fun x => g x - W x x) U (fun a x => weighted P (ω a (x-x₀)) x) C := by
  choose I hi t ht' h using (fun a x => H6.row_choice (hrow a) x)
  have hv (a) : Few m (values (t a)) := (ht a).values_of (ht' a)
  obtain ⟨L,hL,hL',hlabels⟩ := all_labels hf hdef hi hd hp hw
  let bad := fun a b x => ¬ ∀ z, label I P ω a b x z ∈ pool (fee m) L
  have hbad (a b) : pr (bad a b) ≤ ε := by
    obtain ⟨D,hD,hD'⟩ := local_labels hf hdef hi hv hU he h a b
    exact rare_choice hL hL' hD _ (hlabels a b) hD'
  obtain ⟨x₀,hx⟩ := choose_base bad hbad
  let W := fun x => I (x-x₀) x₀
  let C := fun a => values (t a) - pool (fee m) L + errors F - atPt F a
  refine ⟨x₀,W,C,fun _ => hi _ _,?_,hx.trans' ?_⟩
  · intro a
    exact ((((hv a).minus (pool_bound hL)).add (LowDefect.union hf hdef)).minus (hf.atPt a)).mono
      (by unfold residualBits; omega)
  · apply pr_mono
    rintro ⟨x,a⟩ hfail hg
    apply hfail
    have hw' : W (x+a) ∈ F := hi _ _
    have hm := sub_mem_sub (add_mem_add (sub_mem_sub (value_mem (t a) x) (hg x))
      (in_errors hw' x a)) (at_mem hw' a)
    have hr : Cube.deriv g a x - U a x = I a x x + t a x := h a x
    change g (x+a) - g x - U a x = _ at hr
    have h₁ : g (x+a) = I a x x + t a x + U a x + g x :=
      sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hr)
    convert hm using 1
    simp only [Cube.deriv,W,h₁,defect,label,Pi.add_apply,Pi.sub_apply,
      show a+(x-x₀) = x+a-x₀ by abel,show x₀+(x-x₀) = x by abel]
    abel

#print axioms variable_labels

end Cyclic.Partners.Strip
end
