import OrdersPartnersAlphabetBasic

noncomputable section
namespace Cyclic.Orders.Agreement.Alphabet
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Coefficients Denom.Exact Counting
open Cube (defect values pr)
variable {X H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {t n m a b d r j k c : ℕ} {B : Balls V} {A D : Finset V} {P : Fin d → V}

lemma separated (B : Balls V) (W : Finset V) :
    ∃ A ⊆ W, (A : Set V).Pairwise (fun x y => ¬ B.near 4 (x-y)) ∧
      ∀ x ∈ W, ∃ y ∈ A, B.near 4 (x-y) := by
  let S := W.powerset.filter (fun A : Finset V => (A : Set V).Pairwise (fun x y => ¬ B.near 4 (x-y)))
  obtain ⟨A,ha,hmax⟩ := exists_max_image S Finset.card ⟨∅,by simp [S]⟩
  obtain ⟨hw,hs⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp hw,hs,?_⟩
  intro x hx
  by_contra! hn
  have hne : x ∉ A := fun h => hn _ h (by rw [sub_self]; exact B.zero _)
  have h' : insert x A ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hw)),?_⟩
    rw [coe_insert]
    exact hs.insert (fun y hy _ => ⟨hn y hy,fun h => hn y hy (B.symm h)⟩)
  have hbad := hmax _ h'
  rw [card_insert_of_notMem hne] at hbad
  omega

def encounter (B : Balls V) (T : H → Finset V) (v : V) (y : H) :=
  ∃ w ∈ T y, B.near 2 (v-w)

lemma count_encounters (B : Balls V) (T : H → Finset V) (ht : ∀ y, (T y).card ≤ j)
    (hs : (A : Set V).Pairwise (fun x y => ¬ B.near 4 (x-y))) :
    ∑ v ∈ A, pr (encounter B T v) ≤ j := by
  have h (y : H) : (A.filter (fun v => encounter B T v y)).card ≤ j := by
    let U := A.filter (fun v => encounter B T v y)
    have he (v : U) : ∃ w ∈ T y, B.near 2 (v.val-w) := (mem_filter.mp v.property).2
    choose g hg hnear using he
    let e : U → T y := fun v => ⟨g v,hg v⟩
    have hi : Function.Injective e := by
      intro u v huv
      have hh : g u = g v := congrArg Subtype.val huv
      apply Subtype.ext
      by_contra hne
      have hu := hnear u
      rw [hh] at hu
      exact hs (mem_filter.mp u.property).1 (mem_filter.mp v.property).1 hne
        (B.join hu (B.symm (hnear v)))
    exact le_trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e hi) (ht y)
  simp_rw [Cube.pr_num,num_sum]
  rw [← sum_div,div_le_iff₀ (size_pos H),sum_comm]
  calc
    _ ≤ ∑ _ : H, (j:ℝ) := by
      apply sum_le_sum
      intro y _
      rw [sum_boole]
      exact_mod_cast h y
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]; rfl

lemma centers (B : Balls V) (S T : H → Finset V) (hj : 0 < j)
    (hs : ∀ y, (S y).card ≤ j) (ht : ∀ y, (T y).card ≤ j) :
    ∃ A : Finset V, A.card ≤ 4*j*j ∧
    ∀ x, ∃ U : H → Prop, 1/2 < pr U ∧
      ∀ y, U y → ∀ v ∈ S x, encounter B T v y → ∃ u ∈ A, B.near 4 (v-u) := by
  let L : ℝ := 1/(4*j)
  let W := (univ.biUnion S).filter fun v => L ≤ pr (encounter B T v)
  obtain ⟨A,hA,hsep,hcover⟩ := separated B W
  have hl : 0 < L := by unfold L; positivity
  refine ⟨A,?_,?_⟩
  · have hc : (A.card:ℝ)*L ≤ j := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun v hv => (mem_filter.mp (hA hv)).2)).trans (count_encounters B T ht hsep)
    rw [show L = 1/(4*j) from rfl,← div_eq_mul_one_div,div_le_iff₀ (by positivity)] at hc
    rw [mul_comm (j:ℝ)] at hc
    exact_mod_cast hc
  intro x
  let bad (v : S x) (y : H) := pr (encounter B T v.val) < L ∧ encounter B T v.val y
  have hb (v : S x) : pr (bad v) ≤ L := by
    by_cases h : pr (encounter B T v.val) < L
    · exact (Cube.pr_mono fun _ hv => hv.2).trans h.le
    by_contra! hg
    obtain ⟨y,hy⟩ := Cube.pr_exists (hl.trans hg)
    exact h hy.1
  refine ⟨fun y => ¬ ∃ v, bad v y,?_,?_⟩
  · rw [Cube.pr_not]
    have hc : size (S x) ≤ j := by rw [size,Fintype.card_coe]; exact_mod_cast hs x
    have hl' : (j:ℝ)*L = 1/4 := by unfold L; field_simp
    have hu := (Cube.pr_union_bound hb).trans (mul_le_mul_of_nonneg_right hc hl.le)
    linarith
  intro y hy v hv he
  exact hcover _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,hv⟩,
    le_of_not_gt fun h => hy ⟨⟨v,hv⟩,h,he⟩⟩)

theorem simultaneous (B : Balls V) (S T : H → Finset V) (hj : 0 < j)
    (hs : ∀ y, (S y).card ≤ j) (ht : ∀ y, (T y).card ≤ j) (hd : D.card ≤ j)
    {i l : Fin r} (hi : i ≠ l) (f : (Fin r → H) → V)
    (hf : ∀ x, ∃ v ∈ S (x i), B.near 1 (f x-v))
    (hg : ∀ x, ∃ w ∈ T (x l), B.near 1 (f x-w)) (h : Partial B 1 D f) :
    Tags (4*j*j*(4*j*j)*j) (B.near 11) f := by
  obtain ⟨A,hA,hc⟩ := centers B S T hj hs ht
  refine ⟨A+A-D,card_sub_le.trans (Nat.mul_le_mul (card_add_le.trans
    (Nat.mul_le_mul hA hA)) hd),?_⟩
  intro x
  obtain ⟨U,hu,hU⟩ := hc (x i)
  let g := fun y => f (Function.update x l y)
  have good (y : H) (hy : U y) : ∃ u ∈ A, B.near 5 (g y-u) := by
    obtain ⟨v,hv,hv'⟩ := hf (Function.update x l y)
    obtain ⟨w,hw,hw'⟩ := hg (Function.update x l y)
    rw [Function.update_of_ne hi] at hv
    rw [Function.update_self] at hw
    obtain ⟨u,hu,hv''⟩ := hU y hy v hv ⟨w,hw,B.join (B.symm hv') hw'⟩
    exact ⟨u,hu,B.join hv' hv''⟩
  obtain ⟨y,z,he,hy,hz⟩ := split_dense U hu (x l)
  obtain ⟨u,hu,hu'⟩ := good y hy
  obtain ⟨v,hv,hv'⟩ := good z hz
  obtain ⟨w,hw,hw'⟩ := h l x y z
  change B.near 1 (g y + g z - f (Function.update x l (y+z)) - w) at hw'
  rw [he,Function.update_eq_self] at hw'
  refine ⟨_,sub_mem_sub (add_mem_add hu hv) hw,?_⟩
  convert B.minus (B.triangle hu' hv') hw' using 1
  abel

#print axioms simultaneous

end Cyclic.Orders.Agreement.Alphabet
end
