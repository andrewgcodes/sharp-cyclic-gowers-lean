import ShortSamplePattern
import LinkProduct

/-! Combine all the axes and both patterns, followed by both affine
substitutions needed to remove the remaining selector. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Gowers.Glue Finset
set_option autoImplicit false

variable {p k B m d : ℕ} [NeZero p] {L : ℝ}

theorem array_orbit (ρ : Fin k → DistFn p k) (Y : Seeds p k m)
    (hρ : ∀ i, Fibre.Distance B (ρ i)) :
    ∃ d ≤ k*2*cubeCost k m B, ∃ G : Model d, G.PresentationHeight (2^B) ∧
      ∃ g : X p k → Vec d, G.Polynomial g ∧
      ∀ x y i b ω, ρ i (pattern Y i b ω x) (pattern Y i b ω y) ≤
        ((2:ℝ)^B * cubeCost k m B) * G.dist (g x) (g y) := by
  choose n hn G hG g hg h using fun a : Fin k × Bool => pattern_orbit (hρ a.1) Y a.1 a.2
  obtain ⟨D,hD,U,hU,u,hu,hd⟩ := product_polynomial G g hG hg
  refine ⟨D,hD.trans ?_,U,hU,u,hu,?_⟩
  · simpa using Finset.sum_le_sum (s := univ) (fun i _ => hn i)
  · intro x y i b ω
    exact (h (i,b) x y ω).trans (mul_le_mul_of_nonneg_left (hd x y (i,b)) (by positivity))

def replace (i : Fin k) (u : ZMod p) (b : Bool) (x : X p k) : X p k :=
  Function.update x i (if b = true then u + x i else u)

def linearPart (p : ℕ) [NeZero p] (i : Fin k) (b : Bool) : X p k →+ X p k :=
  AddMonoidHom.mk' (fun x j => if j = i ∧ b = false then 0 else x j) (by
    intro x y
    funext j
    dsimp only [Pi.add_apply]
    split <;> simp)

lemma replace_affine (i : Fin k) (u : ZMod p) (b : Bool) (x : X p k) :
    replace i u b x = Pi.single i u + linearPart p i b x := by
  funext j
  by_cases he : j = i
  · subst j
    cases b <;> simp [replace,linearPart]
  · simp [replace,he,linearPart]

theorem replace_orbit (G : Model d) (g : X p k → Vec d)
    (hG : G.PresentationHeight (2^B)) (hg : G.Polynomial g)
    (i : Fin k) (u : ZMod p) :
    ∃ D ≤ 2*d, ∃ U : Model D, U.PresentationHeight (2^B) ∧
      ∃ v : X p k → Vec D, U.Polynomial v ∧
      ∀ x y b, G.dist (g (replace i u b x)) (g (replace i u b y)) ≤ U.dist (v x) (v y) := by
  have h (b : Bool) : G.Polynomial (fun x => g (replace i u b x)) := by
    simp_rw [replace_affine]
    exact hg.comp_add _ _
  obtain ⟨D,hD,U,hU,v,hv,he⟩ := product_polynomial (fun _ : Bool => G)
    (fun b x => g (replace i u b x)) (fun _ => hG) h
  exact ⟨D,by simpa using hD,U,hU,v,hv,he⟩

lemma diff_product {a b c d r : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (hac : |a-c| ≤ r) (hbd : |b-d| ≤ r) : |a*b-c*d| ≤ 2*r := by
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hbd
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans hac

theorem remove_orbit (ρ : Fin k → DistFn p k) (Y : Seeds p k m)
    (hρ : ∀ j, Fibre.Distance B (ρ j)) (i : Fin k) (u : ZMod p)
    (f : X p k → ℝ) (hf : unit f) (h : ArrayBound ρ Y f L) :
    ∃ D ≤ 2*(k*2*cubeCost k m B), ∃ U : Model D, U.PresentationHeight (2^B) ∧
      ∃ v : X p k → Vec D, U.Polynomial v ∧
      ∀ x y, |remove i u f x - remove i u f y| ≤
        2*(L*((2:ℝ)^B*cubeCost k m B)) * U.dist (v x) (v y) := by
  obtain ⟨d,hd,G,hG,g,hg,he⟩ := array_orbit ρ Y hρ
  obtain ⟨D,hD,U,hU,v,hv,hr⟩ := replace_orbit G g hG hg i u
  refine ⟨D,hD.trans (Nat.mul_le_mul_left _ hd),U,hU,v,hv,?_⟩
  intro x y
  have hu := U.dist_nonneg (v x) (v y)
  have ht (b : Bool) : |f (replace i u b x) - f (replace i u b y)| ≤
      L * (((2:ℝ)^B * cubeCost k m B) * U.dist (v x) (v y)) := by
    apply h _ _ _ (by positivity)
    intro j c ω
    exact (he _ _ j c ω).trans (mul_le_mul_of_nonneg_left (hr x y b) (by positivity))
  rw [mul_assoc 2, mul_assoc L]
  exact diff_product (hf _) (hf _) (ht false) (ht true)

omit [NeZero p] in
theorem remove_unit (i : Fin k) (u : ZMod p) (f : X p k → ℝ) (hf : unit f) :
    unit (remove i u f) := by
  intro x
  rw [remove,abs_mul]
  exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)

#print axioms array_orbit
#print axioms remove_orbit
end Cyclic.Coord.Sampling
end
