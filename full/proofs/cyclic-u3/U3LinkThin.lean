import U3LinkCount
import U3DenomWeak

/-!
# A common reduction for the graph and frequency-set cases

Lift an arbitrary finite set in the plane, apply weak PFR to the lifted
set, and keep the same small spectrum for the subsequent lattice count.
-/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network Module
open Cube (len len_mono len_nonneg len_pos len_image)
open scoped Classical Pointwise
set_option autoImplicit false

lemma sum_images {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
    [DecidableEq Y] (A : Finset Z) (f : Z → X) (g : Z → Y)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, f x + f y = f u + f v →
      g x + g y = g u + g v) :
    len (A.image g + A.image g) ≤ len (A.image f + A.image f) := by
  have rep (a) (ha : a ∈ A.image g + A.image g) :
      ∃ x ∈ A, ∃ y ∈ A, g x + g y = a := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  by_cases hn : Nonempty Z
  · choose! x hx y hy he using rep
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun a => f (x a) + f (y a))
    · exact fun _ ha => add_mem_add (mem_image_of_mem _ (hx _ ha)) (mem_image_of_mem _ (hy _ ha))
    intro a ha b hb e
    exact (he a ha).symm.trans ((h _ (hx _ ha) _ (hy _ ha) _ (hx _ hb) _ (hy _ hb) e).trans
      (he b hb))
  · let : IsEmpty Z := not_nonempty_iff.mp hn
    rw [show A = ∅ from eq_empty_of_forall_notMem (fun x => isEmptyElim x)]
    simp [len]

variable {p n c a : ℕ} [NeZero p]

structure Patch (c n : ℕ) (A : Finset (Plane p)) where
  T : Finset (Plane p)
  sub : T ⊆ A
  nonempty : T.Nonempty
  mass : len A / 2^(c*n) ≤ len T
  Ω : Finset (Plane p)
  large : (p:ℝ)^2 / (len A * 2^(c*n^2)) ≤ len Ω
  arc : ∀ θ ∈ Ω, ∀ x ∈ T, ∀ y ∈ T, ‖chi θ (x-y) - 1‖ ≤ 1/32
  o : Plane p
  small : ∀ x ∈ T, ∀ y ∈ T, ∀ i, |(lift Ω o x i:ℝ) - lift Ω o y i| ≤ p/32
  rank : finrank ℤ (vectorSpan ℤ (↑(T.image (lift Ω o)) : Set (V Ω))) ≤ c*n

lemma len_pull {α β : Type} [DecidableEq β] (T : Finset α) (u : α → β)
    (hu : Function.Injective u) {Y : Finset β} (hY : Y ⊆ T.image u) :
    let X := T.filter fun x => u x ∈ Y
    X.image u = Y ∧ len X = len Y := by
  let X := T.filter fun x => u x ∈ Y
  have he : X.image u = Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hY hy)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  refine ⟨he,?_⟩
  change len X = _
  rw [← he,len,len,card_image_of_injective _ hu]

lemma cost_doubling {x y : ℝ} (hn : 2 ≤ n) (hy : 0 ≤ y) (hx : x / (2:ℝ)^(c*n) / 1024 ≤ y) :
    (2:ℝ)^(a*n) * x ≤ 2^((a+c+10)*n) * y := by
  have h1 : x ≤ 2^(c*n)*1024*y := by
    rw [div_div,div_le_iff₀ (by positivity),mul_comm y] at hx
    exact hx
  have hpow : (1024:ℝ) ≤ 2^(10*n) :=
    (show (1024:ℝ) = 2^10 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have he : 2^(a*n)*(2^(c*n)*(1024:ℝ)) ≤ 2^((a+c+10)*n) := by
    rw [add_mul,add_mul,pow_add,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2^(a*n))).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right he hy)

theorem exists_patch (a : ℕ) : ∃ c : ℕ, ∀ {n p : ℕ} [NeZero p], 2 ≤ n →
    ∀ A : Finset (Plane p), A.Nonempty → len (A+A) ≤ (2:ℝ)^(a*n)*len A →
    Nonempty (Patch c n A) := by
  obtain ⟨c,hc⟩ := U3Network.omega a
  let k := a+c+10
  refine ⟨100*k,?_⟩
  intro n p _ hn A ha hd
  obtain ⟨S,hS,hs,Ω,hΩ,hω⟩ := hc hn A ha hd
  obtain ⟨U,hU,hu,hcell⟩ := choose_cells S
  have ht : len A / 2^(c*n) / 1024 ≤ len U :=
    (div_le_div_of_nonneg_right hs (by norm_num)).trans hu
  have hpos := len_pos ha
  have hu' : U.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : 0 < len A / 2^(c*n) / 1024).trans_le ht))
  obtain ⟨o,ho⟩ := hu'
  let l := lift Ω o
  have hsmall := lift_short o ho hcell
    (fun θ hθ _ hx _ hy => hω θ hθ _ (hU hx) _ (hU hy))
  have huh : U ⊆ A := hU.trans hS
  have hlen : len (U.image l) = len U :=
    congrArg Nat.cast (card_image_of_injective _ (lift_injective Ω o))
  have hsum : len (U.image l + U.image l) ≤ len (A+A) := by
    have h := sum_images U id l (fun _ hx _ hy _ hz _ ht e => preserve hsmall hx hy hz ht e)
    rw [image_id] at h
    exact h.trans (len_mono (add_subset_add huh huh))
  have hdu : len (U.image l + U.image l) ≤ 2^(k*n)*len (U.image l) := by
    rw [hlen]
    exact hsum.trans (hd.trans (cost_doubling hn (len_nonneg U) ht))
  obtain ⟨B,hB,hne,hb,hr⟩ := Denom.weak k n (U.image l) ⟨l o,mem_image_of_mem _ ho⟩ hdu
  let T := U.filter fun x => l x ∈ B
  obtain ⟨he,hsize⟩ := len_pull U l (lift_injective Ω o) hB
  have hsub : T ⊆ U := filter_subset _ _
  refine ⟨⟨T,hsub.trans huh,?_,?_,Ω,?_,?_,o,?_,?_⟩⟩
  · exact card_pos.mp (Nat.cast_pos.mp ((len_pos hne).trans_eq hsize.symm))
  · rw [show len T = len B from hsize]
    apply le_trans _ hb
    rw [hlen]
    have ht' := cost_doubling (a := 0) hn (len_nonneg U) ht
    simp only [zero_add,zero_mul,pow_zero,one_mul] at ht'
    rw [← div_le_iff₀' (by positivity)] at ht'
    apply le_trans _ (div_le_div_of_nonneg_right ht' (by positivity : (0:ℝ) ≤ 2^(34*k*n)))
    rw [div_div,← pow_add]
    apply div_le_div_of_nonneg_left (len_nonneg _) (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold k; omega)
  · apply le_trans _ hΩ
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right _ (by unfold k;omega))) hpos.le)
  · exact fun θ hθ x hx y hy => hω θ hθ x (hU (hsub hx)) y (hU (hsub hy))
  · exact fun x hx y hy => hsmall x (hsub hx) y (hsub hy)
  · change finrank ℤ (vectorSpan ℤ (↑(T.image l) : Set (V Ω))) ≤ _
    rw [show T.image l = B from he]
    exact hr.trans (Nat.mul_le_mul_right _ (by omega))

#print axioms exists_patch
end Cyclic.U3.Lifts
