import Theorem84

/-!
# Universal coordinates for a coloured cube family

The vector representing a colour is its evaluation functional on all
admissible functions. This realizes the needed quotient without choosing
a basis of the quotient or a basis of the functions.
-/
noncomputable section
namespace Cyclic
open Counting Cube Finset
open scoped Classical
set_option autoImplicit false

variable {H J V : Type} [Fintype H]

lemma symbols_of_colours (A : H → Prop) (colour : H → J) (f : H → V)
    (h : ∀ x y, A x → A y → colour x = colour y → f x = f y) :
    symbols A f ≤ symbols A colour := by
  by_cases he : Nonempty H
  · let T := univ.filter A
    have rep (u : V) (hu : u ∈ T.image f) : ∃ x ∈ T, f x = u := mem_image.mp hu
    choose! x hx heq using rep
    apply card_le_card_of_injOn (fun u => colour (x u))
    · exact fun _ hu => mem_image_of_mem _ (hx _ hu)
    · intro u hu v hv hc
      exact (heq u hu).symm.trans ((h _ _ (mem_filter.mp (hx u hu)).2
        (mem_filter.mp (hx v hv)).2 hc).trans (heq v hv))
  · let : IsEmpty H := not_nonempty_iff.mp he
    simp [symbols]

variable [AddCommGroup H]

def Admissible (A : H → Prop) (colour : H → J) (E : Box H → Prop) (f : H → ℚ) : Prop :=
  (∀ x y, A x → A y → colour x = colour y → f x = f y) ∧
  ∀ u, E u → delta f u = 0

/-- Corollary 8.6. The retained set and integer-valued functions are
chosen before the rational function or its coefficients. -/
theorem corollary_universal :
    ∃ C : ℕ, ∀ (H J : Type) [AddCommGroup H] [Fintype H]
      (A : H → Prop) (colour : H → J) (E : Box H → Prop) (K M : ℝ),
      2 ≤ K → 1 ≤ M → (symbols A colour : ℝ) ≤ M →
      (∀ u, E u → internal A u) → size H^4/K ≤ num E →
      ∃ (S : Finset H) (r : ℕ) (z : Fin r → H → ℤ),
        (∀ x ∈ S, A x) ∧ size H/K^C ≤ len S ∧
        (r:ℝ) ≤ C*(Real.logb 2 (2*K))^2 ∧
        (∀ i x, |(z i x:ℝ)| ≤ (2:ℝ)^((2+Real.logb 2 (2*M*K))^C)) ∧
        ∀ f, Admissible A colour E f → ∃ c : Fin r → ℚ,
          ∀ x ∈ S, f x = ∑ i, c i * (z i x:ℚ) := by
  obtain ⟨C,hC⟩ := theorem_8_4
  refine ⟨C,?_⟩
  intro H J _ _ A colour E K M hk hm ha hi hc
  let T := {f : H → ℚ // Admissible A colour E f}
  let v := fun x (f : T) => f.val x
  have hv : (symbols A v : ℝ) ≤ M := by
    apply le_trans _ ha
    apply Nat.cast_le.mpr
    exact symbols_of_colours A colour v fun x y hx hy h => funext fun f => f.property.1 x y hx hy h
  have hzero (u) (hu : E u) : delta v u = 0 := by
    funext f
    exact f.property.2 u hu
  obtain ⟨r,hr,W,S,hs,hq⟩ := hC H (T → ℚ) A v 0 K M 1 0 hk hm le_rfl hv
    (hc.trans (num_mono fun u hu => ⟨hi u hu,0,by simp,by simp [hzero u hu]⟩))
  simp only [Nat.cast_zero,zero_add,add_zero,mul_one] at hr hq
  choose! z hz he using fun x hx => (hq x hx).2
  refine ⟨S,r,fun i x => if x ∈ S then z x i else 0,fun x hx => (hq x hx).1,hs,hr,?_,?_⟩
  · intro i x
    by_cases h : x ∈ S
    · simpa only [if_pos h] using hz x h i
    · simp only [if_neg h,Int.cast_zero,abs_zero]
      positivity
  intro f hf
  let t : T := ⟨f,hf⟩
  refine ⟨fun i => W i t,fun x hx => ?_⟩
  have he' := congrFun (he x hx) t
  simp only [Finset.sum_apply,Pi.smul_apply] at he'
  simpa only [v,t,zsmul_eq_mul,if_pos hx,mul_comm] using he'

#print axioms corollary_universal
end Cyclic
