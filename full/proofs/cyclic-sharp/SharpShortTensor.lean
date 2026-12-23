import SharpShortCharacters

/-! Exact quadrature for tensor characters on the space of cube
parameters. Every nonconstant frequency has a translation witnessing
cancellation simultaneously in Haar measure and on the finite grid. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {k d p : ℕ}

abbrev GridArgs (p k d : ℕ) := (Fin k → Grid p d) × Grid p d

def embedArgs (p k d : ℕ) [NeZero p] : GridArgs p k d →+ CubeArgs k d :=
  AddMonoidHom.mk' (fun z => (fun i => embed p d (z.1 i),embed p d z.2))
    (fun x y => Prod.ext (funext fun i => map_add (embed p d) (x.1 i) (y.1 i))
      (map_add (embed p d) x.2 y.2))

lemma embedArgs_apply [NeZero p] (z : GridArgs p k d) :
    embedArgs p k d z = (fun i => embed p d (z.1 i),embed p d z.2) := rfl

def tensor (a : Z d) (b : Fin k → Z d) (z : CubeArgs k d) : ℂ :=
  mFourier a z.2 * ∏ i, mFourier (b i) (z.1 i)

lemma tensor_continuous (a : Z d) (b : Fin k → Z d) :
    Continuous (tensor a b) :=
  ((mFourier a).continuous.comp continuous_snd).mul (continuous_finsetProd _ fun i _ =>
    (mFourier (b i)).continuous.comp ((continuous_apply i).comp continuous_fst))

lemma tensor_add (a : Z d) (b : Fin k → Z d) (x y : CubeArgs k d) :
    tensor a b (x+y) = tensor a b x * tensor a b y := by
  simp only [tensor,Prod.fst_add,Prod.snd_add,Pi.add_apply,torus_char_add,prod_mul_distrib]
  ring

lemma tensor_mul (a a' : Z d) (b b' : Fin k → Z d) (x : CubeArgs k d) :
    tensor (a+a') (b+b') x = tensor a b x * tensor a' b' x := by
  simp only [tensor,Pi.add_apply,mFourier_add,prod_mul_distrib]
  ring

lemma tensor_neg (a : Z d) (b : Fin k → Z d) (x : CubeArgs k d) :
    tensor (-a) (-b) x = conj (tensor a b x) := by
  simp only [tensor,Pi.neg_apply,mFourier_neg,map_mul,map_prod]

lemma tensor_zero (x : CubeArgs k d) : tensor 0 0 x = 1 := by
  simp [tensor,mFourier_zero]

lemma vertex_tensor (a : Z d) (w : Finset (Fin k)) (x : CubeArgs k d) :
    mFourier a (Gowers.vertex x.1 x.2 w) =
      tensor a (fun i => if i ∈ w then a else 0) x := by
  rw [Gowers.vertex,torus_char_add,torus_char_sum,tensor]
  have he (i : Fin k) : mFourier (if i ∈ w then a else 0) (x.1 i) =
      if i ∈ w then mFourier a (x.1 i) else 1 := by split <;> simp [mFourier_zero]
  simp only [he,prod_ite_mem,univ_inter]

lemma finite_char_zero {X : Type} [AddCommGroup X] [Fintype X] (f : X → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {x : X} (hx : f x ≠ 1) :
    (𝔼 y, f y) = 0 := by
  have h := Gowers.expect_translate x f
  simp_rw [hf] at h
  rw [← mul_expect] at h
  exact (mul_eq_zero.mp (show (f x - 1) * (𝔼 y, f y) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem detect_tensor {a : Z d} {b : Fin k → Z d} (hne : ¬(a = 0 ∧ b = 0)) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∃ y : GridArgs p k d, tensor a b (embedArgs p k d y) ≠ 1 := by
  by_cases ha : a = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show b ≠ 0 from fun hb => hne ⟨ha,hb⟩)
    obtain ⟨N,hN⟩ := detect (m := b i) hi
    refine ⟨N,?_⟩
    intro p _ hp
    obtain ⟨u,hu⟩ := hN p hp
    refine ⟨(Pi.single i u,0),?_⟩
    rw [tensor,embedArgs_apply]
    dsimp only
    rw [prod_eq_single i,Pi.single_eq_same,map_zero,torus_char_zero,one_mul]
    · exact hu
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,map_zero,torus_char_zero]
    · simp
  · obtain ⟨N,hN⟩ := detect ha
    refine ⟨N,?_⟩
    intro p _ hp
    obtain ⟨u,hu⟩ := hN p hp
    refine ⟨(0,u),?_⟩
    simpa only [tensor,embedArgs_apply,Pi.zero_apply,map_zero,torus_char_zero,prod_const_one,mul_one] using hu

theorem tensor_exact (a : Z d) (b : Fin k → Z d) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      (∫ z, tensor a b z ∂cubeMeasure k d) = 𝔼 z, tensor a b (embedArgs p k d z) := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,fun _ _ _ => by simp [tensor_zero]⟩
  obtain ⟨N,hN⟩ := detect_tensor h
  refine ⟨N,?_⟩
  intro p _ hp
  obtain ⟨u,hu⟩ := hN p hp
  let : BorelSpace (CubeArgs k d) := Prod.borelSpace
  let : MeasurableAdd (CubeArgs k d) := ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
  rw [haar_char_zero _ _ (tensor_add a b) hu]
  exact (finite_char_zero (fun z => tensor a b (embedArgs p k d z))
    (fun x y => by rw [map_add,tensor_add]) (x := u) hu).symm

#print axioms tensor_exact
end Cyclic.Sharp
end
