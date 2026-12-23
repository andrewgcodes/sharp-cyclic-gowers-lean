import GowersCore

/-!
The mixed cube estimate in every dimension. Averaging a single direction decouples
the two parallel faces. Cauchy–Schwarz then duplicates either face across that
coordinate. Iterating over any subset of directions gives the complete inequality.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

section
omit [Fintype H]

def face (i : Fin d) (F : Finset (Fin d) → H → ℂ) (h : Fin d → H) (x : H) : ℂ :=
  ∏ w ∈ (univ.erase i).powerset, twist w.card (F w (vertex h x w))

theorem vertex_update (h : Fin d → H) (x t : H) {i : Fin d} {w : Finset (Fin d)}
    (hi : i ∉ w) : vertex (Function.update h i t) x w = vertex h x w := by
  unfold vertex
  congr 1
  exact sum_congr rfl fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _

theorem notMem_of_erase_pow {i : Fin d} {w : Finset (Fin d)}
    (hw : w ∈ (univ.erase i).powerset) : i ∉ w :=
  fun hi => notMem_erase i _ (mem_powerset.mp hw hi)

theorem cube_split (F : Finset (Fin d) → H → ℂ) (h : Fin d → H) (i : Fin d) (x t : H) :
    cube F (Function.update h i t) x =
      face i F h x * conj (face i (fun w => F (insert i w)) h (x+t)) := by
  have he : (univ : Finset (Fin d)).powerset = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i)]
  unfold cube face
  rw [← powerset_univ, he, prod_powerset_insert (notMem_erase i _), map_prod]
  congr 1
  · refine prod_congr rfl fun w hw => ?_
    rw [vertex_update _ _ _ (notMem_of_erase_pow hw)]
  · refine prod_congr rfl fun w hw => ?_
    have hi := notMem_of_erase_pow hw
    rw [vertex_insert _ _ hi, Function.update_self, vertex_update _ _ _ hi,
      card_insert_of_notMem hi, twist_succ]

theorem face_erase (i : Fin d) (F : Finset (Fin d) → H → ℂ) :
    face i (fun w => F (w.erase i)) = face i F := by
  funext h x
  exact prod_congr rfl fun w hw => by simp only [erase_eq_of_notMem (notMem_of_erase_pow hw)]

theorem face_erase_insert (i : Fin d) (F : Finset (Fin d) → H → ℂ) :
    face i (fun w => F ((insert i w).erase i)) = face i F := by
  funext h x
  exact prod_congr rfl fun w hw => by simp only [erase_insert (notMem_of_erase_pow hw)]

end

theorem expect_update (i : Fin d) (G : (Fin d → H) → ℂ) :
    (𝔼 h, 𝔼 t, G (Function.update h i t)) = 𝔼 h, G h := by
  have haux (h : Fin d → H) (t : H) :
      Function.update h i (h i + t) = h + Pi.single i t := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  calc
    _ = 𝔼 h : Fin d → H, 𝔼 t : H, G (h + Pi.single i t) := by
      refine expect_congr rfl fun h _ => ?_
      rw [← expect_translate (h i) (fun t => G (Function.update h i t))]
      simp only [haux]
    _ = _ := by
      rw [expect_comm]
      have he (t : H) : (𝔼 h, G (h + Pi.single i t)) = 𝔼 h, G h :=
        Fintype.expect_equiv (Equiv.addRight (Pi.single i t)) _ _ fun _ => rfl
      simp only [he, Fintype.expect_const]

theorem mixed_pair (F : Finset (Fin d) → H → ℂ) (i : Fin d) :
    mixed F = 𝔼 h, (𝔼 x, face i F h x) * conj (𝔼 y, face i (fun w => F (insert i w)) h y) := by
  unfold mixed
  rw [← expect_update i]
  refine expect_congr rfl fun h _ => ?_
  simp only [cube_split]
  exact expect_pair _ _

theorem mixed_reflect (F : Finset (Fin d) → H → ℂ) (i : Fin d)
    (hc : face i (fun w => F (insert i w)) = face i F) :
    ‖mixed F‖ = 𝔼 h, ‖𝔼 x, face i F h x‖ ^ 2 := by
  rw [mixed_pair F i]
  simp only [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_expect,
    Complex.norm_real]
  exact Real.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)

theorem mixed_CS (F : Finset (Fin d) → H → ℂ) (i : Fin d) :
    ‖mixed F‖ ^ 2 ≤ ‖mixed (fun w => F (w.erase i))‖ * ‖mixed (fun w => F (insert i w))‖ := by
  rw [mixed_pair F i, mixed_reflect _ i ((face_erase_insert i F).trans (face_erase i F).symm),
    mixed_reflect (fun w => F (insert i w)) i (by simp only [insert_idem]), face_erase]
  exact complex_CS _ _

def restrictFaces (s v : Finset (Fin d)) (F : Finset (Fin d) → H → ℂ)
    : Finset (Fin d) → H → ℂ := fun w => F ((w \ s) ∪ v)

theorem mixed_CS_iter (s : Finset (Fin d)) (F : Finset (Fin d) → H → ℂ) :
    ‖mixed F‖ ^ (2^s.card) ≤ ∏ v ∈ s.powerset, ‖mixed (restrictFaces s v F)‖ := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have he : restrictFaces ∅ ∅ F = F := by funext w; simp [restrictFaces]
    simp [he]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', pow_mul, prod_powerset_insert hi]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (mixed_CS F i) _)
    rw [mul_pow]
    apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
    · apply le_trans (ih (fun w => F (w.erase i)))
      apply le_of_eq
      refine prod_congr rfl fun v hv => ?_
      have hvi : i ∉ v := fun h => hi (mem_powerset.mp hv h)
      have he : restrictFaces s v (fun w => F (w.erase i)) = restrictFaces (insert i s) v F := by
        funext w
        unfold restrictFaces
        apply congrArg F
        ext j
        by_cases he : j = i
        · simp [he, hvi]
        · simp [he]
      rw [he]
    · apply le_trans (ih (fun w => F (insert i w)))
      apply le_of_eq
      refine prod_congr rfl fun v _ => ?_
      have he : restrictFaces s v (fun w => F (insert i w)) =
          restrictFaces (insert i s) (insert i v) F := by
        funext w
        unfold restrictFaces
        apply congrArg F
        ext j
        by_cases he : j = i <;> simp [he]
      rw [he]

theorem gowers_CS (F : Finset (Fin d) → H → ℂ) :
    ‖mixed F‖ ≤ ∏ w, U d (F w) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _)
    (prod_nonneg fun _ _ => U_nonneg _ _) (show (2:ℕ)^d ≠ 0 by positivity)).mp
  rw [← prod_pow]
  simp only [U_pow_norm]
  have he (v : Finset (Fin d)) : restrictFaces univ v F = fun _ => F v := by
    funext w
    unfold restrictFaces
    apply congrArg F
    ext j
    simp
  have ht := mixed_CS_iter univ F
  rw [powerset_univ, card_univ, Fintype.card_fin] at ht
  simp only [he] at ht
  exact ht

#print axioms mixed_CS
#print axioms gowers_CS


theorem twist_sum {α : Type} [Fintype α] (n : ℕ) (f : α → ℂ) :
    twist n (∑ a, f a) = ∑ a, twist n (f a) := by
  unfold twist
  split <;> simp

theorem mixed_sum {α : Type} [Fintype α] (d : ℕ) (f : α → H → ℂ) :
    mixed (fun _ : Finset (Fin d) => fun x => ∑ a, f a x) =
    ∑ p : Finset (Fin d) → α, mixed (fun w => f (p w)) := by
  unfold mixed cube
  simp only [twist_sum, Fintype.prod_sum, expect_sum_comm]

theorem U_sum {α : Type} [Fintype α] (d : ℕ) (f : α → H → ℂ) :
    U d (fun x => ∑ a, f a x) ≤ ∑ a, U d (f a) := by
  apply (pow_le_pow_iff_left₀ (U_nonneg _ _)
    (sum_nonneg fun _ _ => U_nonneg _ _) (show (2:ℕ)^d ≠ 0 by positivity)).mp
  rw [U_pow_norm, mixed_sum]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum fun p _ => gowers_CS (fun w => f (p w)))
  rw [← Fintype.prod_sum (fun _ : Finset (Fin d) => fun a : α => U d (f a))]
  simp

theorem U_add_le (d : ℕ) (f g : H → ℂ) :
    U d (fun x => f x + g x) ≤ U d f + U d g := by
  simpa [Fintype.sum_bool] using U_sum d (fun b : Bool => if b then f else g)

theorem U_const_mul (d : ℕ) (c : ℂ) (f : H → ℂ) :
    U d (fun x => c * f x) = ‖c‖ * U d f := by
  apply (pow_left_inj₀ (U_nonneg _ _) (mul_nonneg (norm_nonneg _) (U_nonneg _ _))
    (show (2:ℕ)^d ≠ 0 by positivity)).mp
  rw [U_pow_norm, mul_pow, U_pow_norm]
  unfold mixed cube
  simp only [twist_mul, prod_mul_distrib, ← mul_expect, norm_mul, norm_prod, norm_twist]
  simp

theorem U_translate (d : ℕ) (f : H → ℂ) (t : H) :
    U d (fun x => f (t+x)) = U d f := by
  have ht (h : Fin d → H) (x : H) (w : Finset (Fin d)) :
      t + vertex h x w = vertex h (t+x) w := by simp [vertex, add_assoc]
  have hm : mixed (fun _ : Finset (Fin d) => fun x => f (t+x)) =
      mixed (fun _ : Finset (Fin d) => f) := by
    unfold mixed cube
    refine expect_congr rfl fun h _ => ?_
    simp only [ht]
    exact expect_translate t (cube (fun _ => f) h)
  unfold U
  rw [hm]

theorem U_conj (d : ℕ) (f : H → ℂ) : U d (fun x => conj (f x)) = U d f := by
  unfold U mixed cube
  simp only [twist_conj, ← map_prod, ← conj_expect, Complex.norm_conj]

theorem U_one_bound (d : ℕ) {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : U d f ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (U_nonneg _ _) zero_le_one (show (2:ℕ)^d ≠ 0 by positivity)).mp
  rw [U_pow_norm, one_pow]
  unfold mixed cube
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro h _
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro x _
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => by rw [norm_twist]; exact hf _)

theorem U_mean_le (d : ℕ) (f : H → ℂ) : ‖𝔼 x, f x‖ ≤ U d f := by
  let F : Finset (Fin d) → H → ℂ := fun w => if w = ∅ then f else fun _ => 1
  have hc (h : Fin d → H) (x : H) : cube F h x = f x := by
    unfold cube
    rw [prod_eq_single_of_mem ∅ (mem_univ _)]
    · simp [F, twist]
    · intro w _ hw
      simp [F, hw]
  have hm : mixed F = 𝔼 x, f x := by simp only [mixed, hc, Fintype.expect_const]
  rw [← hm]
  apply le_trans (gowers_CS F)
  rw [← mul_prod_erase _ _ (mem_univ ∅)]
  have he : F ∅ = f := if_pos rfl
  rw [he]
  apply mul_le_of_le_one_right (U_nonneg _ _)
  apply prod_le_one (fun _ _ => U_nonneg _ _)
  intro w hw
  have hne := (mem_erase.mp hw).1
  exact U_one_bound d (fun x => by simp [F, hne])

#print axioms U_sum
#print axioms U_add_le
#print axioms U_const_mul
#print axioms U_mean_le

end Cyclic.Gowers
