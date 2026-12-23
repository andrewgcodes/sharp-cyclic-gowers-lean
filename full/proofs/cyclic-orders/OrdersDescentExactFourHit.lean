import OrdersDescentExactFourPatch

/-! Each matching label recovers the desired real state throughout
the local neighborhood. The auxiliary fast characters need no further
constraints in the Bohr neighborhood. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Nil (integral)
open Guard
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m r u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {B W : ℝ} {Z : ZMod p → Vec m} {E : Finset (ZMod p)}

def output (P : Projection γ χ u q B W M) : Vec (dim m u q) →ₗ[ℝ] State m :=
  (read P).comp (encode P.R P.dual).symm.toLinearMap

@[simp] lemma output_encode (P : Projection γ χ u q B W M) (X : Bundle m u q) :
    output P (encode P.R P.dual X) = read P X := by
  simp [output]

lemma increase {C D : ℝ} {d : ℕ} {f : ZMod p → Vec d} {w : ZMod p → ℂ}
    (h : Stable C f w) (hle : C ≤ D) : Stable D f w := by
  refine ⟨h.1,fun x => (h.2.1 x).trans hle,h.2.2.1,fun x y z hz => ?_⟩
  have hl := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
  obtain ⟨ha,hb⟩ := h.2.2.2 x y z hz
  exact ⟨ha.trans hl,hb.imp_right (fun h' => h'.trans hl)⟩

variable [NeZero p] (P : Projection γ χ u q ((2:ℝ)^n) W M)

theorem realize (hn : 2 ≤ n) (h : Cost m u q n) (hz : Lifts n Z)
    (hg : Grid E Z n) (i : Label Z u q) :
    ∃ (f : ZMod p → Vec (dim m u q)) (w : ZMod p → ℂ),
      Stable ((2:ℝ)^(100*n)) f w ∧ ∀ x X, Target P Z n x X → Match E i x X →
        Hit γ χ (100*n) (output P) f w x (read P X) := by
  have hbound : ∀ a ∈ patch P Z n E i, ‖a‖ ≤ budget n / 2 := by
    rintro _ ⟨_,_,ha,_,rfl⟩
    exact (encode_bound _ _ _).trans
      ((mul_le_mul_of_nonneg_left ha.bound (zero_le_one.trans (scale_one _ _))).trans h.coarse)
  obtain ⟨f,w,hstable,_,hw⟩ := Guard.extend (compatible hn h hz hg i)
    (budget_four hn) hbound (ambient_affine P)
  refine ⟨f,w,increase hstable (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)),?_⟩
  intro x X ht hmatch
  have hm : encode P.R P.dual X ∈ patch P Z n E i := ⟨x,X,ht,hmatch,rfl⟩
  obtain ⟨hf,h0⟩ := hw x _ hm 0 (by rw [add_zero]; exact ht.fit.encoded)
    (by rw [norm_zero]; unfold budget; positivity)
  refine ⟨h0,?_,?_⟩
  · rw [hf,add_zero,output_encode]
  intro y hy hy'
  obtain ⟨hfit,hread,hnorm⟩ := h.small (P:=P) hy hy'
  have he := (ht.fit.add hfit).encoded
  rw [map_add] at he
  obtain ⟨he',hw'⟩ := hw _ _ hm _ he hnorm
  refine ⟨hw',?_⟩
  rw [he',map_add,output_encode,output_encode,hread]
  rfl

theorem realize_all (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n)
    (hz : Lifts n Z) (he : eps n ≤ Cube.pr (· ∈ E)) (hg : Grid E Z n) :
    ∃ (f : Label Z u q → ZMod p → Vec (dim m u q)) (w : Label Z u q → ZMod p → ℂ),
      (∀ i, Stable ((2:ℝ)^(100*n)) (f i) (w i)) ∧ ∀ x X, Target P Z n x X →
        eps (100*n) ≤ Cube.pr (fun i =>
          Hit γ χ (100*n) (output P) (f i) (w i) x (read P X)) := by
  choose f w hs hw using realize P hn (cost hn hz.size hu hq) hz hg
  refine ⟨f,w,hs,fun x X ht => ?_⟩
  exact (match_prob hn hu hq hz he ht).trans (Cube.pr_mono fun i hi => hw i x X ht hi)

#print axioms realize_all
end Cyclic.Orders.NearFour.Exact.Fast
end
