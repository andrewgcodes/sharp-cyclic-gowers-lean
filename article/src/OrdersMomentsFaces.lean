import OrdersMomentsCorrection

/-! The three support equations, and the cochain on a translated upper face.
All three equations are needed. The second one supplies the dummy axes,
and the third one is the descent step. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k m : ℕ} {H A J : Type} [AddCommGroup H] [AddCommGroup A]

def sign (u : Word k) : ℤ := (-1)^u.card

def upper (u : Word k) (c : Params k H) : Params k H := (c.1, slot u c)

def lower (u : Word k) (c : Params k H) : Params k H := (c.1, c.2 - ∑ j ∈ u, c.1 j)

def face (u : Word k) (f : H → A) (c : Params k H) : A :=
  sign u • diff uᶜ f (upper u c)

def translate (u : Word k) (a : Word k → Params k H → A) (c : Params k H) :=
  sign u • a u (lower u c)

def Equation (a : Word k → Params k H → A) (i : Fin k)
    (c : Params k H) (b : H) (u : Word k) : Prop :=
  if i ∈ u then a u (grow i c b) = a u (tail i c b) ∧
    a u (grow i c b) = a u c + a (u.erase i) (tail i c b)
  else a u (grow i c b) = a u c + a u (tail i c b)

def Laws [Fintype H] (a : Word k → Params k H → A) (m : ℕ) (η : ℝ) : Prop :=
  ∀ i, pr (fun z : Params k H × H => ¬∀ u, u.card ≤ m → Equation a i z.1 z.2 u) ≤ η

lemma sign_sign (u : Word k) (a : A) : sign u • sign u • a = a := by
  rw [smul_smul,sign,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

lemma sign_insert {u : Word k} {i : Fin k} (hi : i ∉ u) : sign (insert i u) = -sign u := by
  rw [sign,sign,card_insert_of_notMem hi,pow_succ,mul_neg_one]

lemma cast_sign (u : Word k) (a : J → ℤ) :
    castRow (sign u • a) = sign u • castRow a := by
  ext j
  simp [castRow,Pi.smul_apply,zsmul_eq_mul]

lemma abs_sign (u : Word k) (a : J → ℤ) (j : J) :
    |((sign u • a : J → ℤ) j : ℝ)| = |(a j : ℝ)| := by
  simp [Pi.smul_apply,sign,abs_mul,abs_pow]

lemma lower_upper (u : Word k) (c : Params k H) : lower u (upper u c) = c := by
  simp [lower,upper,slot_eq]

lemma upper_lower (u : Word k) (c : Params k H) : upper u (lower u c) = c := by
  simp [lower,upper,slot_eq]

def translateEquiv (u : Word k) : Equiv.Perm (Params k H) :=
  ⟨lower u,upper u,upper_lower u,lower_upper u⟩

lemma sum_pin (u : Word k) (i : Fin k) (b : H) :
    ∑ j ∈ u, pin i b j = if i ∈ u then b else 0 := by simp [pin]

lemma sum_update (u : Word k) (h : Steps k H) (i : Fin k) (b : H) :
    ∑ j ∈ u, Function.update h i b j = (∑ j ∈ u, h j) + if i ∈ u then b - h i else 0 := by
  simp only [step_update,Pi.add_apply,sum_add_distrib,sum_pin]

lemma lower_grow (u : Word k) (c : Params k H) (i : Fin k) (b : H) :
    lower u (grow i c b) = (c.1 + pin i b,c.2 - (∑ j ∈ u, c.1 j) - if i ∈ u then b else 0) := by
  simp only [lower,grow,Pi.add_apply,sum_add_distrib,sum_pin,sub_sub]

lemma lower_tail {u : Word k} {i : Fin k} (hi : i ∉ u) (c : Params k H) (b : H) :
    lower u (tail i c b) = tail i (lower u c) b := by
  simp only [lower,tail,sum_update,if_neg hi,add_zero]
  exact Prod.ext rfl (by dsimp; abel)

def swapTest (i : Fin k) : Equiv.Perm (Params k H × H) where
  toFun z := ((Function.update z.1.1 i z.2,z.1.2-z.2),z.1.1 i)
  invFun z := ((Function.update z.1.1 i z.2,z.1.2+z.1.1 i),z.1.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

lemma swapTest_grow (i : Fin k) (c : Params k H) (b : H) :
    grow i (swapTest i (c,b)).1 (swapTest i (c,b)).2 = (c.1 + pin i b,c.2-b) := by
  apply Prod.ext
  · ext j
    by_cases hj : j = i <;> simp [grow,swapTest,pin,hj,add_comm]
  · rfl

lemma swapTest_tail (i : Fin k) (c : Params k H) (b : H) :
    tail i (swapTest i (c,b)).1 (swapTest i (c,b)).2 = c := by simp [tail,swapTest]

lemma translate_split {a : Word k → Params k H → A} (u : Word k)
    (i : Fin k) (c : Params k H) (b : H)
    (h : let z := if i ∈ u then swapTest i (lower u c,b) else (lower u c,b)
         Equation a i z.1 z.2 u) :
    Split uᶜ (translate u a) i c b := by
  by_cases hi : i ∈ u
  · simp only [hi,if_true,Equation,swapTest_grow,swapTest_tail] at h
    simp only [Split,translate,mem_compl,hi,not_true_eq_false,if_false,add_zero,
      lower_grow,if_true]
    exact congrArg _ h.1
  · simp only [hi,if_false,Equation] at h
    simp only [Split,translate,mem_compl,hi,not_false_eq_true,if_true,lower_tail hi,
      lower_grow,if_false,sub_zero]
    exact (congrArg (sign u • ·) h).trans (smul_add _ _ _)

lemma translate_approx [Fintype H] {a : Word k → Params k H → A} {η : ℝ}
    (ha : Laws a m η) (u : Word k) (hu : u.card ≤ m) : Approx uᶜ (translate u a) η := by
  intro i
  let e := ((translateEquiv u (H := H)).prodCongr (Equiv.refl H)).trans
    (if i ∈ u then swapTest i else Equiv.refl _)
  let P := fun z : Params k H × H => ¬∀ v, v.card ≤ m → Equation a i z.1 z.2 v
  refine (pr_mono ?_).trans ((pr_equiv e P).le.trans (ha i))
  intro z hz he
  apply hz
  apply translate_split
  have hv := he u hu
  by_cases hi : i ∈ u
  · simp only [e,hi,if_true] at hv ⊢
    exact hv
  · simp only [e,hi,if_false] at hv ⊢
    exact hv

#print axioms translate_approx
end Cyclic.Orders.Moments
end
