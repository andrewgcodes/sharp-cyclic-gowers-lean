import OrdersQuotDefs
import GowersCS

/-! Simultaneous testing of finitely many observables on pairwise
independent samples. The exceptional set is joint in the base and seed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Concentration
open MeasureTheory Finset Filter
open scoped Classical BigOperators
set_option autoImplicit false

variable {X Ω I : Type} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype I]
  (m : Measure X) [IsProbabilityMeasure m] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem second_moment {ι : Type} [Fintype ι] [Nonempty ι] (b : ι → Ω → X)
    (h₁ : ∀ i, MeasurePreserving (b i) μ m)
    (h₂ : ∀ i j, i ≠ j → MeasurePreserving (fun p => (b i p,b j p)) μ (m.prod m))
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p => ((𝔼 i, f (b i p)) - ∫ x, f x ∂m)^2) μ ∧
    (∫ p, ((𝔼 i, f (b i p)) - ∫ x, f x ∂m)^2 ∂μ) ≤ 1/(Fintype.card ι : ℝ) := by
  let c := ∫ x, f x ∂m
  have hi : Integrable f m := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  have h0 : 0 ≤ c := integral_nonneg fun x => (hb x).1
  have hc : c ≤ 1 := (integral_mono hi (integrable_const 1) (fun x => (hb x).2)).trans_eq
    (by simp)
  let u := fun x => f x - c
  have hu : Measurable u := hf.sub measurable_const
  have hub (x) : ‖u x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    unfold u
    constructor <;> linarith [(hb x).1,(hb x).2]
  have huv : (∫ x, u x ∂m) = 0 := by
    unfold u
    rw [integral_sub hi (integrable_const c),integral_const,probReal_univ,one_smul]
    exact sub_self c
  let p := fun i j ω => u (b i ω) * u (b j ω)
  have hp (i j) : Integrable (p i j) μ := by
    have hh : AEStronglyMeasurable (p i j) μ :=
      ((hu.comp (h₁ i).measurable).mul (hu.comp (h₁ j).measurable)).aestronglyMeasurable
    refine Integrable.of_bound hh 1 (Eventually.of_forall fun ω => ?_)
    simp only [p,norm_mul]
    exact mul_le_one₀ (hub _) (norm_nonneg _) (hub _)
  have hoff (i j : ι) (hij : i ≠ j) : ∫ ω, p i j ω ∂μ = 0 := by
    let g := fun z : X × X => u z.1 * u z.2
    have hg : Measurable g := (hu.comp measurable_fst).mul (hu.comp measurable_snd)
    have h := integral_map (μ := μ) (h₂ i j hij).measurable.aemeasurable hg.aestronglyMeasurable
    rw [(h₂ i j hij).map_eq] at h
    refine h.symm.trans ?_
    unfold g
    rw [integral_prod_mul,huv,zero_mul]
  have hd (i) : ∑ j, ∫ ω, p i j ω ∂μ ≤ 1 := by
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hji => hoff i j hji.symm)]
    refine (integral_mono (hp i i) (integrable_const 1) (fun ω => ?_)).trans_eq (by simp)
    exact (le_abs_self _).trans (by
      change ‖p i i ω‖ ≤ 1
      simp only [p,norm_mul]
      exact mul_le_one₀ (hub _) (norm_nonneg _) (hub _))
  have eq (ω) : ((𝔼 i, f (b i ω)) - ∫ x, f x ∂m)^2 =
      (∑ i, ∑ j, p i j ω) / (Fintype.card ι : ℝ)^2 := by
    change ((𝔼 i, f (b i ω)) - c)^2 = _
    have hh : ((𝔼 i, f (b i ω)) - c) = 𝔼 i, u (b i ω) := by
      simp only [u,expect_sub_distrib,Fintype.expect_const]
    rw [hh,Fintype.expect_eq_sum_div_card,div_pow,sq (∑ i, u (b i ω)),sum_mul_sum]
  have hs (i) : Integrable (fun ω => ∑ j, p i j ω) μ :=
    integrable_finsetSum univ (fun j _ => hp i j)
  simp only [eq]
  refine ⟨(integrable_finsetSum univ (fun i _ => hs i)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => hs i)]
  have hbs : ∑ i, ∫ ω, ∑ j, p i j ω ∂μ ≤ ∑ _ : ι, (1 : ℝ) := by
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hp i j)]
    exact hd i
  refine (div_le_div_of_nonneg_right hbs (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hpos : 0 < (Fintype.card ι:ℝ) := by positivity
  field_simp

#print axioms second_moment

/-- The sample budget is fixed before the base, and the same bad set
works for all observables. No independence beyond pairs is required. -/
theorem simultaneous {Y : Type} [MeasurableSpace Y]
    (b : ℕ → Y → Ω → X) (hm : ∀ n, Measurable (Function.uncurry (b n)))
    (h₁ : ∀ n x, MeasurePreserving (b n x) μ m)
    (h₂ : ∀ i j, i ≠ j → ∀ x, MeasurePreserving
      (fun p => (b i x p,b j x p)) μ (m.prod m))
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ P : ℕ, 0 < P ∧ ∀ M : ℕ, P ≤ M → ∀ [NeZero M],
      ∃ Bad : Y × Ω → Prop, MeasurableSet {z | Bad z} ∧
        (∀ x, μ.real {p | Bad (x,p)} ≤ ε) ∧
        ∀ x p, ¬Bad (x,p) → ∀ i, (𝔼 n : ZMod M, f i (b n.val x p)) ≤
          (∫ y, f i y ∂m) + δ := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((Fintype.card I:ℝ)/(δ^2 * ε))
  have hP₀ : 0 < (P:ℝ) := lt_of_le_of_lt (by positivity) hP
  refine ⟨P, Nat.cast_pos.mp hP₀, ?_⟩
  intro M hM _
  have hM' : (P:ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M:ℝ) := hP₀.trans_le hM'
  let D (i : I) (z : Y × Ω) :=
    ((𝔼 n : ZMod M, f i (b n.val z.1 z.2)) - ∫ y, f i y ∂m)^2
  let T (z : Y × Ω) := ∑ i, D i z
  have hD (i : I) : Measurable (D i) := by
    simp only [D,Fintype.expect_eq_sum_div_card]
    exact (((Finset.measurable_fun_sum _ (fun n _ => (hf i).comp (hm n.val))).div_const _).sub
      measurable_const).pow_const _
  have hmT : Measurable T := Finset.measurable_fun_sum _ (fun i _ => hD i)
  refine ⟨fun z => δ^2 ≤ T z, measurableSet_le measurable_const hmT, ?_, ?_⟩
  · intro x
    have hsecond (i : I) := second_moment m μ (fun n : ZMod M => b n.val x)
      (fun _ => h₁ _ x) (fun i j hij => h₂ _ _ ((ZMod.val_injective M).ne hij) x)
      (f i) (hf i) (hb i)
    have hi (i : I) : Integrable (fun p => D i (x,p)) μ := (hsecond i).1
    have ht : Integrable (fun p => T (x,p)) μ :=
      integrable_finsetSum univ (fun i _ => hi i)
    have hn : 0 ≤ᵐ[μ] (fun p => T (x,p)) :=
      Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    refine (mul_meas_ge_le_integral_of_nonneg hn ht (δ^2)).trans ?_
    unfold T
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine (sum_le_sum (s := univ) (fun i _ => (hsecond i).2)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card,mul_one_div,div_le_iff₀ hp]
    exact ((div_lt_iff₀' (by positivity)).mp (hP.trans_le hM')).le
  · intro x p hh i
    have ht : T (x,p) < δ^2 := lt_of_not_ge hh
    have hd' : D i (x,p) < δ^2 :=
      lt_of_le_of_lt (single_le_sum (s := univ) (f := fun i => D i (x,p))
        (fun _ _ => sq_nonneg _) (mem_univ i)) ht
    have hh' := (sq_lt_sq.mp hd')
    rw [abs_of_pos hd] at hh'
    exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hh'.le))

#print axioms simultaneous
end Cyclic.Orders.Nil.Concentration
end
