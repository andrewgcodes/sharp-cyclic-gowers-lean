import OrdersMomentsFaces

/-! Compare one more endpoint in the third split equation to descend to
smaller supports. No union over the coordinates of the coefficient row. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k m : ℕ} {H A J : Type} [AddCommGroup H] [AddCommGroup A]

lemma diff_insert {u : Word k} {i : Fin k} (hi : i ∉ u)
    (f : H → A) (c : Params k H) : diff (insert i u) f c =
    diff u f c - diff u f (c.1,c.2 + c.1 i) :=
  predict_insert hi (fun z : Params k H => f z.2) c 0

lemma diff_congr (s : Word k) (f : H → A) {c d : Params k H} (hx : c.2 = d.2)
    (hh : ∀ j ∈ s, c.1 j = d.1 j) : diff s f c = diff s f d :=
  signed_congr (fun u hu => congrArg f (slot_congr u hx fun j hj => hh j (hu hj)))

lemma face_empty (f : H → A) (c : Params k H) : face ∅ f c = diff univ f c := by
  simp [face,upper,slot_eq,sign]

lemma face_descend {u : Word k} {i : Fin k} (hi : i ∉ u)
    (f : H → A) (c : Params k H) (b : H) :
    face u f (tail i c b) = face (insert i u) f (grow i c b) - face (insert i u) f c := by
  let s := (insert i u)ᶜ
  have hs : i ∉ s := by simp [s]
  have hc : uᶜ = insert i s := by
    ext j
    by_cases e : j = i <;> simp [s,e,hi]
  have ht : diff s f (upper u (tail i c b)) = diff s f (upper (insert i u) c) := by
    apply diff_congr
    · simp only [upper,tail,slot_insert hi,slot_eq,sum_update,if_neg hi,add_zero]
      abel
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun e => hs (e ▸ hj)) _ _
  have hg : diff s f ((upper u (tail i c b)).1,(upper u (tail i c b)).2 +
      (upper u (tail i c b)).1 i) = diff s f (upper (insert i u) (grow i c b)) := by
    apply diff_congr
    · simp only [upper,tail,grow,slot_insert hi,slot_eq,sum_update,if_neg hi,add_zero,
        Function.update_self,Pi.add_apply,sum_add_distrib,sum_pin,pin_self]
      abel
    intro j hj
    have e : j ≠ i := fun h => hs (h ▸ hj)
    simp [upper,tail,grow,e,pin_ne e]
  rw [face,hc,diff_insert hs,ht,hg,face,face,sign_insert hi,neg_smul,neg_smul,smul_sub]
  dsimp [s]
  abel

def error [Fintype H] (a : Word k → Params k H → J → ℤ) (f : H → J → ℝ) (u : Word k) :=
  pr (fun c => face u f c ≠ castRow (a u c))

variable [Fintype H]

lemma descend_error {a : Word k → Params k H → J → ℤ} {η : ℝ} (ha : Laws a m η)
    (f : H → J → ℝ) {u : Word k} {i : Fin k} (hi : i ∉ u)
    (hu : (insert i u).card ≤ m) :
    error a f u ≤ error a f (insert i u) + error a f (insert i u) + η := by
  let v := insert i u
  let P := fun c => face v f c ≠ castRow (a v c)
  have h := (union_bound _ _).trans (add_le_add (pr_grow i P).le (pr_pad P H).le)
  rw [error,← pr_tail i]
  refine combine h (ha i) ?_
  rintro ⟨c,b⟩ he hq
  obtain ⟨hx,hy⟩ := not_or.mp he
  simp only [P,v,ne_eq,not_not] at hx hy hq ⊢
  have h₁ := hq (insert i u) hu
  rw [Equation,if_pos (mem_insert_self _ _),erase_insert hi] at h₁
  rw [face_descend hi,hx,hy,h₁.2]
  ext j
  simp [castRow]

lemma descend_zero {a : Word k → Params k H → J → ℤ} {η : ℝ} (ha : Laws a m η)
    (f : H → J → ℝ) (u : Word k) (hu : u.card ≤ m) :
    error a f ∅ + η ≤ 2^u.card * (error a f u + η) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hd := descend_error ha f hi hu
    rw [card_insert_of_notMem hi] at hu ⊢
    refine (ih (by omega)).trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def descentCost (k : ℕ) := volume k * (repairCost k + 1)

lemma descentCost_pos (k : ℕ) : 0 < descentCost k :=
  mul_pos (volume_pos k) (add_pos (repairCost_pos k) zero_lt_one)

theorem individual {a : Word k → Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Laws a m η) (hb : 0 ≤ B)
    (hm : ∀ u, u.card ≤ m → ∀ c j, |(a u c j : ℝ)| ≤ B)
    (hsmall : k * (volume k * η) ≤ threshold k) (u : Word k) (hu : u.card ≤ m) :
    ∃ f : H → J → ℝ, (∀ x j, |f x j| ≤ volume k * (volume k * B)) ∧
      (∀ c, ∃ z : J → ℤ, diff uᶜ f c = castRow z) ∧
      error a f u ≤ repairCost k * η ∧ error a f ∅ ≤ descentCost k * η := by
  have ht (c : Params k H) (j : J) : |(translate u a c j : ℝ)| ≤ B := by
    rw [translate,abs_sign]
    exact hm u hu _ _
  obtain ⟨f,hf,hd,he⟩ := integer_cochain hη (translate_approx ha u hu) hb ht hsmall
  have hu' : error a f u ≤ repairCost k * η := by
    let P := fun c => diff uᶜ f c ≠ castRow (translate u a c)
    have hp := (pr_equiv (translateEquiv u (H := H)).symm P).le.trans he
    refine (pr_mono ?_).trans hp
    intro c hc hc'
    change diff uᶜ f (upper u c) = castRow (sign u • a u (lower u (upper u c))) at hc'
    rw [lower_upper,cast_sign] at hc'
    exact hc (by rw [face,hc',sign_sign])
  refine ⟨f,hf,hd,hu',?_⟩
  have hpow : (2:ℝ)^u.card ≤ volume k :=
    pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ u)
  calc
    _ ≤ error a f ∅ + η := le_add_of_nonneg_right hη
    _ ≤ _ := descend_zero ha f u hu
    _ ≤ volume k * (repairCost k * η + η) :=
      mul_le_mul hpow (add_le_add hu' le_rfl) (add_nonneg (pr_range _).1 hη) (volume_pos k).le
    _ = _ := by unfold descentCost; ring

#print axioms individual
end Cyclic.Orders.Moments
end
