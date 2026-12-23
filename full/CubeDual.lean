import GowersCS

/-!
# A sufficient condition for the dual bound under every affine pullback

The factors in a cubic convolution are arbitrary complex functions of
modulus at most one. Taking convex combinations gives the class in §10.9.
We allow complex coefficients of total absolute value at most one.
The last theorem deduces the bound from this representation. It does
not assume that the linear part of the affine map is onto.
-/

noncomputable section
namespace Cyclic.Gowers
open Finset
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

variable {s : ℕ} {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

def cubicConvolution (F : Finset (Fin s) → A → ℂ) (x : A) : ℂ :=
  𝔼 t : Fin s → A, ∏ w ∈ (univ.erase (∅ : Finset (Fin s))), F w (vertex t x w)

/-- An explicit finite representation. The empty vertex is unused. -/
def CubeBall (s : ℕ) (w : B → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin m → Finset (Fin s) → B → ℂ),
    (∑ i, ‖c i‖) ≤ 1 ∧ (∀ i v x, ‖F i v x‖ ≤ 1) ∧
    ∀ x, w x = ∑ i, c i * cubicConvolution (F i) x

theorem convolution_bound (F : Finset (Fin s) → A → ℂ)
    (hF : ∀ w x, ‖F w x‖ ≤ 1) (u : A → ℂ) :
    ‖𝔼 x, u x * conj (cubicConvolution F x)‖ ≤ U s u := by
  let V (w : Finset (Fin s)) (x : A) :=
    if w = ∅ then u x else twist w.card (conj (F w x))
  have eq : mixed V = 𝔼 x, u x * conj (cubicConvolution F x) := by
    unfold mixed
    rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    rw [cubicConvolution, conj_expect, mul_expect]
    refine expect_congr rfl fun t _ => ?_
    unfold cube
    rw [← mul_prod_erase _ _ (mem_univ ∅), map_prod]
    have he : twist (∅ : Finset (Fin s)).card (V ∅ (vertex t x ∅)) = u x := by
      simp [V, vertex, twist]
    rw [he]
    congr 1
    refine prod_congr rfl fun w hw => ?_
    have hw' := (mem_erase.mp hw).1
    simp only [V, if_neg hw']
    unfold twist
    split <;> simp
  rw [← eq]
  apply le_trans (gowers_CS V)
  rw [← mul_prod_erase _ _ (mem_univ ∅), show V ∅ = u by funext x; simp [V]]
  apply mul_le_of_le_one_right (U_nonneg _ _)
  apply prod_le_one (fun _ _ => U_nonneg _ _)
  intro w hw
  have hne := (mem_erase.mp hw).1
  exact U_one_bound s (fun x => by simpa [V, hne] using hF w x)

/-- Translation of the auxiliary steps by the image of uniform steps on A
preserves their uniform law on B, even for the zero homomorphism. -/
theorem convolution_affine (F : Finset (Fin s) → B → ℂ)
    (a : B) (φ : A →+ B) (x : A) :
    cubicConvolution F (a + φ x) =
      𝔼 b : Fin s → B, cubicConvolution
        (fun w y => F w (a + φ y + ∑ i ∈ w, b i)) x := by
  unfold cubicConvolution
  conv_rhs => rw [expect_comm]
  symm
  apply (expect_congr rfl (g := fun _ : Fin s → A =>
      𝔼 b : Fin s → B, ∏ w ∈ univ.erase ∅, F w (vertex b (a + φ x) w)) ?_).trans
    (Fintype.expect_const _)
  intro t _
  rw [← expect_translate (fun i => φ (t i))
    (fun b => ∏ w ∈ univ.erase ∅, F w (vertex b (a + φ x) w))]
  refine expect_congr rfl fun b _ => prod_congr rfl fun w _ => ?_
  simp only [vertex, map_add, map_sum, Pi.add_apply, sum_add_distrib]
  congr 1
  abel

/-- Expand a combination pulled back to A as a new combination on A. -/
theorem CubeBall.affine {w : B → ℂ} (hw : CubeBall s w) (a : B) (φ : A →+ B) :
    CubeBall s (fun x => w (a + φ x)) := by
  obtain ⟨m, c, F, hc, hF, hrep⟩ := hw
  let I := Fin m × (Fin s → B)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let n := Fintype.card (Fin s → B)
  let z (i : I) := c i.1 / (n : ℂ)
  let G (i : I) (v : Finset (Fin s)) (x : A) :=
    F i.1 v (a + φ x + ∑ j ∈ v, i.2 j)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := Fin s → B))
  refine ⟨Fintype.card I, z ∘ e, G ∘ e, ?_, fun i v _ => hF (e i).1 v _, ?_⟩
  · change ∑ i, ‖z (e i)‖ ≤ 1
    rw [Equiv.sum_comp e (fun i => ‖z i‖), Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) hc
    change (∑ _ : Fin s → B, ‖c i / (n : ℂ)‖) = ‖c i‖
    rw [sum_const, card_univ, nsmul_eq_mul, norm_div, Complex.norm_natCast]
    exact mul_div_cancel₀ _ hn
  · intro x
    change w (a + φ x) = ∑ i, z (e i) * cubicConvolution (G (e i)) x
    rw [hrep, Equiv.sum_comp e (fun i => z i * cubicConvolution (G i) x), Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [convolution_affine, Fintype.expect_eq_sum_div_card, ← mul_div_assoc, mul_sum, sum_div]
    refine sum_congr rfl fun b _ => ?_
    change (c i * cubicConvolution (G (i,b)) x) / (n : ℂ) =
      (c i / (n : ℂ)) * cubicConvolution (G (i,b)) x
    ring

/-- No boundedness assumption on the function u paired with the witness. -/
theorem CubeBall.bound {w : A → ℂ} (hw : CubeBall s w) (u : A → ℂ) :
    ‖𝔼 x, u x * conj (w x)‖ ≤ U s u := by
  obtain ⟨m,c,F,hc,hF,hrep⟩ := hw
  simp_rw [hrep, map_sum, mul_sum, map_mul]
  rw [expect_sum_comm]
  apply le_trans (norm_sum_le _ _)
  refine le_trans (b := ∑ i, ‖c i‖ * U s u) (sum_le_sum fun i _ => ?_) ?_
  · have e : ∀ x, u x * (conj (c i) * conj (cubicConvolution (F i) x)) =
        conj (c i) * (u x * conj (cubicConvolution (F i) x)) :=
      fun x => mul_left_comm _ _ _
    simp_rw [e]
    rw [← mul_expect, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (convolution_bound (F i) (hF i) u) (norm_nonneg _)
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (U_nonneg _ _) hc

theorem CubeBall.affine_bound {w : B → ℂ} (hw : CubeBall s w) (a : B)
    (φ : A →+ B) (u : A → ℂ) :
    ‖𝔼 x, u x * conj (w (a + φ x))‖ ≤ U s u :=
  (hw.affine a φ).bound u

#print axioms convolution_bound
#print axioms convolution_affine
#print axioms CubeBall.affine
#print axioms CubeBall.affine_bound
end Cyclic.Gowers
end
